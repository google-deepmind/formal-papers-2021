module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Huy Chieu, Nguyen Thi Quynh Trang,
   Ha Anh Tuan, "Quadratic Growth and Strong Metric Subregularity of the Subdifferential for a
   Class of Non-prox-regular Functions", arXiv:2109.03399, https://arxiv.org/abs/2109.03399.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.Coderivative
public import PaperLib.Optimization.VariationalAnalysis.ExtendedTwiceDiff
public import PaperLib.Optimization.VariationalAnalysis.GraphicalDerivative
public import PaperLib.Optimization.VariationalAnalysis.ProxRegularity
public import PaperLib.Optimization.VariationalAnalysis.TwiceEpiDifferentiability
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2109_03399.SubregularGrowth

import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2109_03399.SumRules

/-!
# Quadratic Growth and Strong Metric Subregularity for Sums with Extended Twice Differentiable
Functions

This module formalizes Theorem 4.1 and Remark 4.1 of Chieu, Trang, and Tuan
(arXiv:2109.03399): for `f = φ + ψ`, where `φ` is twice differentiable at `xBar` in the extended
sense with gradient `g` and extended Hessian `A`, `ψ` is locally lower semicontinuous around
`xBar`, `-g ∈ ∂ψ(xBar)`, and `ψ` is subdifferentially continuous, prox-regular, and twice
epi-differentiable at `xBar` for `-g`, six second-order characterizations of quadratic growth and
strong metric subregularity of `∂f` at `(xBar, 0)` are equivalent, and the exact quadratic growth
modulus equals the graphical-derivative infimum.

## Main Definitions
- `Papers.arxiv_2109_03399.theorem41ModulusInf`

## Main Theorems
- `Papers.arxiv_2109_03399.theorem41ModulusInf_eq_graphicalDerivInf`
- `Papers.arxiv_2109_03399.zero_mem_proximalSubdiff_add_of_extendedTwiceDiff_proxRegular`
- `Papers.arxiv_2109_03399.theorem_4_1_tfae`
- `Papers.arxiv_2109_03399.theorem_4_1_i_iff_ii`
- `Papers.arxiv_2109_03399.theorem_4_1_i_iff_iii`
- `Papers.arxiv_2109_03399.theorem_4_1_i_iff_iv`
- `Papers.arxiv_2109_03399.theorem_4_1_i_iff_v`
- `Papers.arxiv_2109_03399.theorem_4_1_i_iff_vi`
- `Papers.arxiv_2109_03399.theorem_4_1_modulus`
- `Papers.arxiv_2109_03399.theorem_4_1`
- `Papers.arxiv_2109_03399.remark_4_1_zero_phi`

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2109_03399

open Filter MeasureTheory Set Topology VariationalAnalysis
open scoped InnerProductSpace NNReal

section PrivateHelpers

private lemma ereal_add_ne_bot_of_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    a + b ≠ ⊥ := by
  cases a with
  | bot => exact (ha rfl).elim
  | top =>
    cases b with
    | bot => exact (hb rfl).elim
    | top => simp
    | coe r => simp
  | coe r =>
    cases b with
    | bot => exact (hb rfl).elim
    | top => simp
    | coe s => rw [← EReal.coe_add]; exact EReal.coe_ne_bot _

private lemma ereal_add_ne_top_of_ne_top {a b : EReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    a + b ≠ ⊤ := by
  cases a with
  | bot => simp
  | top => exact (ha rfl).elim
  | coe r =>
    cases b with
    | bot => simp
    | top => exact (hb rfl).elim
    | coe s => rw [← EReal.coe_add]; exact EReal.coe_ne_top _

private lemma ereal_toReal_add_of_finite {a b : EReal}
    (ha_bot : a ≠ ⊥) (ha_top : a ≠ ⊤) (hb_bot : b ≠ ⊥) (hb_top : b ≠ ⊤) :
    (a + b).toReal = a.toReal + b.toReal := by
  conv_lhs =>
    rw [← EReal.coe_toReal ha_top ha_bot, ← EReal.coe_toReal hb_top hb_bot, ← EReal.coe_add]
  exact EReal.toReal_coe _

private lemma ereal_liminf_le_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {c : EReal} (h : ∀ᶠ x in l, u x ≤ c) :
    Filter.liminf u l ≤ c := by
  rw [Filter.liminf_eq, sSup_le_iff]
  intro b hb
  rcases (hb.and h).exists with ⟨x, hbx, hxc⟩
  exact hbx.trans hxc

private lemma quadratic_lower_bound_of_secondSubderiv_nonneg
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → EReal} {xBar : H} {r : ℝ}
    (hbot : f xBar ≠ ⊥) (htop : f xBar ≠ ⊤)
    (hge : ∀ w : H, (0 : EReal) ≤ VariationalAnalysis.secondSubderiv f xBar 0 w)
    (hr : 0 < r) :
    ∃ δ > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar δ,
      (((f xBar).toReal - (r / 2) * ‖x - xBar‖ ^ 2 : ℝ) : EReal) ≤ f x := by
  by_contra hno
  push Not at hno
  have hex : ∀ k : ℕ, ∃ x ∈ Metric.closedBall xBar (1 / ((k : ℝ) + 1)),
      f x < (((f xBar).toReal - (r / 2) * ‖x - xBar‖ ^ 2 : ℝ) : EReal) :=
    fun k ↦ hno (1 / ((k : ℝ) + 1)) (by positivity)
  choose x hxB hxlt using hex
  have hx_ne : ∀ k, x k ≠ xBar := fun k heq ↦ by
    have hlt := hxlt k
    rw [heq, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero,
      EReal.coe_toReal htop hbot] at hlt
    exact lt_irrefl _ hlt
  let t : ℕ → ℝ := fun k ↦ ‖x k - xBar‖
  let w : ℕ → H := fun k ↦ (t k)⁻¹ • (x k - xBar)
  have ht_pos : ∀ k, 0 < t k := fun k ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hx_ne k))
  have ht_lim : Tendsto t atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (ht_pos k).le)
      (fun k ↦ by simpa [t, Metric.mem_closedBall, dist_eq_norm] using hxB k)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hw_sphere : ∀ k, w k ∈ Metric.sphere (0 : H) 1 := fun k ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos k).le)]
    exact inv_mul_cancel₀ (ht_pos k).ne'
  rcases (isCompact_sphere (0 : H) 1).tendsto_subseq hw_sphere with ⟨wBar, _, σ, hσ, hw_lim⟩
  have hsd_le : VariationalAnalysis.secondSubderiv f xBar 0 wBar ≤
      Filter.liminf (fun k ↦ VariationalAnalysis.secondDiffQuotient f xBar 0 (t (σ k)) (w (σ k)))
        atTop :=
    VariationalAnalysis.secondSubderiv_le_liminf_seq hbot htop
      (fun k ↦ ht_pos (σ k)) (ht_lim.comp hσ.tendsto_atTop) hw_lim
  have hq_le : ∀ k, VariationalAnalysis.secondDiffQuotient f xBar 0 (t (σ k)) (w (σ k)) ≤
      ((-r : ℝ) : EReal) := fun k ↦ by
    rw [VariationalAnalysis.secondDiffQuotient_apply]
    have hx_eq : xBar + t (σ k) • w (σ k) = x (σ k) := by
      dsimp [w]
      rw [smul_smul, mul_inv_cancel₀ (ht_pos (σ k)).ne', one_smul, add_sub_cancel]
    rw [hx_eq, inner_zero_left, mul_zero, sub_zero]
    have hlt_k : f (x (σ k)) ≤
        (((f xBar).toReal - (r / 2) * (t (σ k)) ^ 2 : ℝ) : EReal) := (hxlt (σ k)).le
    have hadd_le : f (x (σ k)) + ((-(f xBar).toReal : ℝ) : EReal) ≤
        (((-(r / 2) * (t (σ k)) ^ 2 : ℝ) : EReal)) := by
      calc f (x (σ k)) + ((-(f xBar).toReal : ℝ) : EReal)
          ≤ (((f xBar).toReal - (r / 2) * (t (σ k)) ^ 2 : ℝ) : EReal) +
              ((-(f xBar).toReal : ℝ) : EReal) := add_le_add_left hlt_k _
        _ = (((-(r / 2) * (t (σ k)) ^ 2 : ℝ) : EReal)) := by
            rw [← EReal.coe_add]
            congr 1
            ring
    have hmul_pos : (0 : EReal) ≤ ((2 / (t (σ k)) ^ 2 : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (by have := ht_pos (σ k); positivity)
    have hprod := mul_le_mul_of_nonneg_left hadd_le hmul_pos
    have hsimp : ((2 / (t (σ k)) ^ 2 : ℝ) : EReal) *
        (((-(r / 2) * (t (σ k)) ^ 2 : ℝ) : EReal)) = ((-r : ℝ) : EReal) := by
      rw [← EReal.coe_mul]
      congr 1
      have htne : t (σ k) ≠ 0 := (ht_pos (σ k)).ne'
      field_simp [htne]
    rw [hsimp] at hprod
    exact hprod
  have hlim_le : Filter.liminf
      (fun k ↦ VariationalAnalysis.secondDiffQuotient f xBar 0 (t (σ k)) (w (σ k))) atTop ≤
      ((-r : ℝ) : EReal) :=
    ereal_liminf_le_of_eventually_le (Filter.Eventually.of_forall hq_le)
  have hcontr : (0 : EReal) ≤ ((-r : ℝ) : EReal) := (hge wBar).trans (hsd_le.trans hlim_le)
  have hcontr' : (0 : ℝ) ≤ -r := by exact_mod_cast hcontr
  linarith

end PrivateHelpers

/-! ### Graphical-Derivative Infimum Formula -/

section ModulusInf

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The infimum of `(⟪A w, w⟫_ℝ + ⟪z, w⟫_ℝ) / ‖w‖ ^ 2` over pairs `(w, z)` in the graph of the
graphical derivative of `innerLimitingSubdiff ψ` at `(xBar, -g)`, with the convention
`0 / 0 = ⊤`. -/
noncomputable def theorem41ModulusInf (ψ : H → EReal) (xBar g : H) (A : H →L[ℝ] H) : EReal :=
  sInf {a : EReal | ∃ w : H, ∃ z ∈ VariationalAnalysis.graphicalDeriv
    (VariationalAnalysis.innerLimitingSubdiff ψ) xBar (-g) w,
    (w = 0 ∧ a = ⊤) ∨ (w ≠ 0 ∧ a = (((⟪A w, w⟫_ℝ + ⟪z, w⟫_ℝ) / ‖w‖ ^ 2 : ℝ) : EReal))}

/-- Unfolding identity for `theorem41ModulusInf`. -/
theorem theorem41ModulusInf_def (ψ : H → EReal) (xBar g : H) (A : H →L[ℝ] H) :
    theorem41ModulusInf ψ xBar g A =
      sInf {a : EReal | ∃ w : H, ∃ z ∈ VariationalAnalysis.graphicalDeriv
        (VariationalAnalysis.innerLimitingSubdiff ψ) xBar (-g) w,
        (w = 0 ∧ a = ⊤) ∨ (w ≠ 0 ∧ a = (((⟪A w, w⟫_ℝ + ⟪z, w⟫_ℝ) / ‖w‖ ^ 2 : ℝ) : EReal))} := by
  rfl

/-- Lower bound characterization of `theorem41ModulusInf`. -/
theorem le_theorem41ModulusInf_iff {ψ : H → EReal} {xBar g : H} {A : H →L[ℝ] H} {a : EReal} :
    a ≤ theorem41ModulusInf ψ xBar g A ↔
      ∀ w ≠ 0, ∀ z ∈ VariationalAnalysis.graphicalDeriv
        (VariationalAnalysis.innerLimitingSubdiff ψ) xBar (-g) w,
        a ≤ (((⟪A w, w⟫_ℝ + ⟪z, w⟫_ℝ) / ‖w‖ ^ 2 : ℝ) : EReal) := by
  rw [theorem41ModulusInf_def, le_sInf_iff]
  constructor
  · intro h w hw z hz
    exact h _ ⟨w, z, hz, Or.inr ⟨hw, rfl⟩⟩
  · rintro h _ ⟨w, z, hz, ⟨_, rfl⟩ | ⟨hw, rfl⟩⟩
    · exact le_top
    · exact h w hw z hz

/-- When `φ` is extended twice differentiable at `xBar` with gradient `g` and extended Hessian `A`
and `ψ` is lower semicontinuous around `xBar`, `theorem41ModulusInf ψ xBar g A` coincides with
`graphicalDerivInf (fun x ↦ φ x + ψ x) xBar`. -/
theorem theorem41ModulusInf_eq_graphicalDerivInf
    [FiniteDimensional ℝ H] [MeasureSpace H] [BorelSpace H]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure H)]
    {φ ψ : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar g A)
    (hψ_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt ψ x) :
    theorem41ModulusInf ψ xBar g A = graphicalDerivInf (fun x ↦ φ x + ψ x) xBar := by
  rw [theorem41ModulusInf_def, graphicalDerivInf_def]
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, z, hz, hcase⟩
    have hz' : A w + z ∈ VariationalAnalysis.graphicalDeriv
        (VariationalAnalysis.innerLimitingSubdiff (fun x ↦ φ x + ψ x)) xBar 0 w := by
      rw [theorem_3_1_graphicalDeriv hφ hψ_lsc w, zero_sub]
      exact ⟨z, hz, rfl⟩
    refine ⟨w, A w + z, hz', ?_⟩
    rcases hcase with ⟨hw0, rfl⟩ | ⟨hw, rfl⟩
    · exact Or.inl ⟨hw0, rfl⟩
    · exact Or.inr ⟨hw, by rw [inner_add_left]⟩
  · rintro ⟨w, z', hz', hcase⟩
    rw [theorem_3_1_graphicalDeriv hφ hψ_lsc w, zero_sub] at hz'
    rcases hz' with ⟨z, hz, rfl⟩
    refine ⟨w, z, hz, ?_⟩
    rcases hcase with ⟨hw0, rfl⟩ | ⟨hw, rfl⟩
    · exact Or.inl ⟨hw0, rfl⟩
    · exact Or.inr ⟨hw, by rw [inner_add_left]⟩

end ModulusInf

/-! ### Proximal Stationarity of the Sum -/

section ProximalStationarity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `φ` is extended twice differentiable at `xBar` with gradient `g` and extended Hessian `A`,
and `ψ` is prox-regular at `xBar` for `-g`, then `0` belongs to the proximal subdifferential of
`φ + ψ` at `xBar`. -/
theorem zero_mem_proximalSubdiff_add_of_extendedTwiceDiff_proxRegular
    [FiniteDimensional ℝ H] [MeasureSpace H] [BorelSpace H]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure H)]
    {φ ψ : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar g A)
    (hψ_prox : VariationalAnalysis.IsProxRegularAtFor ψ xBar (-g)) :
    (0 : H) ∈ VariationalAnalysis.proximalSubdiff (fun x ↦ φ x + ψ x) xBar := by
  have hψ_p : -g ∈ VariationalAnalysis.proximalSubdiff ψ xBar :=
    VariationalAnalysis.mem_proximalSubdiff_of_isProxRegularAtFor hψ_prox
  rcases VariationalAnalysis.mem_proximalSubdiff_iff.mp hψ_p with
    ⟨hψ_bot, hψ_top, r₁, hr₁, δ₁, hδ₁, hψ_bound⟩
  rcases VariationalAnalysis.isExtendedTwiceDiffAt_iff.mp hφ with
    ⟨U, _, _, hU, _, _, hfin, _, _, _, _⟩
  have hlo := (Asymptotics.isLittleO_iff.mp hφ.isLittleO_quadraticExpansion) zero_lt_one
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hU hlo) with ⟨δ₂, hδ₂, hδ₂_sub⟩
  let δ : ℝ := min δ₁ (δ₂ / 2)
  have hδ : 0 < δ := lt_min hδ₁ (half_pos hδ₂)
  let r : ℝ := r₁ + ‖A‖ + 2
  have hr : 0 ≤ r := by positivity
  refine VariationalAnalysis.mem_proximalSubdiff_iff.mpr
    ⟨ereal_add_ne_bot_of_ne_bot hφ.ne_bot hψ_bot,
      ereal_add_ne_top_of_ne_top hφ.ne_top hψ_top, r, hr, δ, hδ, fun x hx ↦ ?_⟩
  have hx_dist : ‖x - xBar‖ ≤ δ := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hx_cb₁ : x ∈ Metric.closedBall xBar δ₁ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hx_dist.trans (min_le_left _ _)
  have hx_b₂ : x ∈ Metric.ball xBar δ₂ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hx_dist.trans (min_le_right _ _)).trans_lt (half_lt_self hδ₂)
  have hx_U : x ∈ U := (hδ₂_sub hx_b₂).1
  have hx_lo := (hδ₂_sub hx_b₂).2
  simp only [Real.norm_eq_abs, norm_pow, abs_of_nonneg (norm_nonneg _), one_mul] at hx_lo
  have hφ_abs : -(‖x - xBar‖ ^ 2) ≤ (φ x).toReal - (φ xBar).toReal - ⟪g, x - xBar⟫_ℝ -
      (1 / 2) * ⟪x - xBar, A (x - xBar)⟫_ℝ := (abs_le.mp hx_lo).1
  have hquad_abs : |⟪x - xBar, A (x - xBar)⟫_ℝ| ≤ ‖A‖ * ‖x - xBar‖ ^ 2 := by
    calc |⟪x - xBar, A (x - xBar)⟫_ℝ|
        ≤ ‖x - xBar‖ * ‖A (x - xBar)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x - xBar‖ * (‖A‖ * ‖x - xBar‖) := by gcongr; exact A.le_opNorm _
      _ = ‖A‖ * ‖x - xBar‖ ^ 2 := by ring
  have hquad_lo : -(‖A‖ * ‖x - xBar‖ ^ 2) ≤ ⟪x - xBar, A (x - xBar)⟫_ℝ :=
    (abs_le.mp hquad_abs).1
  have hφ_low_real : (φ xBar).toReal + ⟪g, x - xBar⟫_ℝ -
      ((‖A‖ + 2) / 2) * ‖x - xBar‖ ^ 2 ≤ (φ x).toReal := by
    linarith
  have hφ_low : (((φ xBar).toReal + ⟪g, x - xBar⟫_ℝ -
      ((‖A‖ + 2) / 2) * ‖x - xBar‖ ^ 2 : ℝ) : EReal) ≤ φ x := by
    rw [← EReal.coe_toReal (hfin x hx_U).2 (hfin x hx_U).1]
    exact EReal.coe_le_coe_iff.mpr hφ_low_real
  have hψ_low := hψ_bound x hx_cb₁
  have hsum_low := add_le_add hφ_low hψ_low
  rw [← EReal.coe_add] at hsum_low
  refine le_trans ?_ hsum_low
  rw [ereal_toReal_add_of_finite hφ.ne_bot hφ.ne_top hψ_bot hψ_top, inner_zero_left, add_zero,
    inner_neg_left, EReal.coe_le_coe_iff]
  dsimp [r]
  linarith

end ProximalStationarity

/-! ### Main Characterization and Exact Modulus Formula -/

section MainTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasureSpace H] [BorelSpace H]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure H)]

/-- Six-way equivalence characterizing the quadratic growth condition and strong metric
subregularity of the limiting subdifferential for `f = φ + ψ` when `φ` is extended twice
differentiable at `xBar` and `ψ` is subdifferentially continuous, prox-regular, and twice
epi-differentiable at `xBar` for `-g`. -/
theorem theorem_4_1_tfae
    {φ ψ : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hφ_bot : ∀ x, φ x ≠ ⊥)
    (hψ_bot : ∀ x, ψ x ≠ ⊥)
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar g A)
    (hψ_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt ψ x)
    (hstat : -g ∈ VariationalAnalysis.innerLimitingSubdiff ψ xBar)
    (hψ_sc : VariationalAnalysis.IsSubdifferentiallyContinuousAtFor ψ xBar (-g))
    (hψ_prox : VariationalAnalysis.IsProxRegularAtFor ψ xBar (-g))
    (hψ_ted : VariationalAnalysis.IsTwiceEpiDiffAtFor ψ xBar (-g)) :
    List.TFAE [
      SatisfiesQGC (fun x ↦ φ x + ψ x) xBar,
      VariationalAnalysis.IsStronglyMetricallySubregularAt
          (VariationalAnalysis.innerLimitingSubdiff (fun x ↦ φ x + ψ x)) xBar 0 ∧
        ∀ w : H, (0 : EReal) ≤
          (⟪A w, w⟫_ℝ : EReal) + VariationalAnalysis.secondSubderiv ψ xBar (-g) w,
      VariationalAnalysis.IsStronglyMetricallySubregularAt
          (VariationalAnalysis.innerLimitingSubdiff (fun x ↦ φ x + ψ x)) xBar 0 ∧
        IsLocalMin (fun x ↦ φ x + ψ x) xBar,
      ∀ w ≠ 0, ∀ z ∈ VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar (-g) w,
        0 < ⟪A w, w⟫_ℝ + ⟪z, w⟫_ℝ,
      ∃ c : ℝ, 0 < c ∧ ∀ w : H, ∀ z ∈ VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar (-g) w,
        c * ‖w‖ ^ 2 ≤ ⟪A w, w⟫_ℝ + ⟪z, w⟫_ℝ,
      ∀ w ≠ 0, (0 : EReal) <
        (⟪A w, w⟫_ℝ : EReal) + VariationalAnalysis.secondSubderiv ψ xBar (-g) w
    ] := by
  let f : H → EReal := fun x ↦ φ x + ψ x
  have hf_bot : ∀ x, f x ≠ ⊥ := fun x ↦ ereal_add_ne_bot_of_ne_bot (hφ_bot x) (hψ_bot x)
  have hψ_bot_at : ψ xBar ≠ ⊥ := hψ_bot xBar
  have hψ_top_at : ψ xBar ≠ ⊤ :=
    VariationalAnalysis.ne_top_of_mem_limitingSubdiff
      (VariationalAnalysis.mem_innerLimitingSubdiff_iff.mp hstat)
  have hf_bot_at : f xBar ≠ ⊥ := hf_bot xBar
  have hf_top_at : f xBar ≠ ⊤ := ereal_add_ne_top_of_ne_top hφ.ne_top hψ_top_at
  have hf_llsc : VariationalAnalysis.IsLocallyLowerSemicontinuousAt f xBar :=
    isLocallyLowerSemicontinuousAt_add_of_isExtendedTwiceDiffAt hφ
      hψ_prox.isLocallyLowerSemicontinuousAt
  have hsd_eq : ∀ w : H, VariationalAnalysis.secondSubderiv f xBar 0 w =
      (⟪A w, w⟫_ℝ : EReal) + VariationalAnalysis.secondSubderiv ψ xBar (-g) w := fun w ↦ by
    have h := theorem_3_1_secondSubderiv hφ hψ_bot_at hψ_top_at (vBar := 0) w
    simpa [f, zero_sub, real_inner_comm] using h
  have h0_prox : (0 : H) ∈ VariationalAnalysis.proximalSubdiff f xBar :=
    zero_mem_proximalSubdiff_add_of_extendedTwiceDiff_proxRegular hφ hψ_prox
  have hi_iff_vi : SatisfiesQGC f xBar ↔
      ∀ w ≠ 0, (0 : EReal) <
        (⟪A w, w⟫_ℝ : EReal) + VariationalAnalysis.secondSubderiv ψ xBar (-g) w := by
    have hq := VariationalAnalysis.quadraticGrowth_iff_secondSubderiv_pos hf_bot_at hf_top_at
    simp only [hsd_eq] at hq
    rw [← hq, satisfiesQGC_iff]
    constructor
    · rintro ⟨κ, hκ⟩
      rcases isStrongLocalMinWith_iff.mp hκ with ⟨_, _, hκ_pos, γ, hγ, hbound⟩
      exact ⟨κ, hκ_pos, γ, hγ, hbound⟩
    · rintro ⟨κ, hκ_pos, γ, hγ, hbound⟩
      exact ⟨κ, isStrongLocalMinWith_iff.mpr ⟨hf_bot_at, hf_top_at, hκ_pos, γ, hγ, hbound⟩⟩
  have hi_imp_v : SatisfiesQGC f xBar →
      ∃ c : ℝ, 0 < c ∧ ∀ w : H, ∀ z ∈ VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar (-g) w,
        c * ‖w‖ ^ 2 ≤ ⟪A w, w⟫_ℝ + ⟪z, w⟫_ℝ := by
    intro hqgc
    rcases satisfiesQGC_iff.mp hqgc with ⟨κ, hκ⟩
    rcases isStrongLocalMinWith_iff.mp hκ with ⟨_, _, hκ_pos, γ, hγ, hbound⟩
    refine ⟨κ, hκ_pos, fun w z hz ↦ ?_⟩
    have hge_sd : ((κ * ‖w‖ ^ 2 : ℝ) : EReal) ≤ VariationalAnalysis.secondSubderiv f xBar 0 w :=
      VariationalAnalysis.secondSubderiv_ge_of_quadraticGrowth hγ hbound w
    rw [hsd_eq w,
      ← VariationalAnalysis.coe_inner_eq_secondSubderiv_of_mem_graphicalDeriv
        hψ_prox hψ_sc hψ_ted hz,
      ← EReal.coe_add] at hge_sd
    exact EReal.coe_le_coe_iff.mp hge_sd
  have hv_imp_iv : (∃ c : ℝ, 0 < c ∧ ∀ w : H, ∀ z ∈ VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar (-g) w,
        c * ‖w‖ ^ 2 ≤ ⟪A w, w⟫_ℝ + ⟪z, w⟫_ℝ) →
      ∀ w ≠ 0, ∀ z ∈ VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar (-g) w,
        0 < ⟪A w, w⟫_ℝ + ⟪z, w⟫_ℝ := by
    rintro ⟨c, hc, hle⟩ w hw z hz
    exact lt_of_lt_of_le (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hw))) (hle w z hz)
  have hiv_imp_iii : (∀ w ≠ 0, ∀ z ∈ VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar (-g) w,
        0 < ⟪A w, w⟫_ℝ + ⟪z, w⟫_ℝ) →
      VariationalAnalysis.IsStronglyMetricallySubregularAt
          (VariationalAnalysis.innerLimitingSubdiff f) xBar 0 ∧ IsLocalMin f xBar := by
    intro hiv
    have hpos_f : ∀ w ≠ 0, ∀ z' ∈ VariationalAnalysis.graphicalDeriv
        (VariationalAnalysis.innerLimitingSubdiff f) xBar 0 w, 0 < ⟪z', w⟫_ℝ := by
      intro w hw z' hz'
      rw [theorem_3_1_graphicalDeriv hφ hψ_lsc w, zero_sub] at hz'
      rcases hz' with ⟨z, hz, rfl⟩
      rw [inner_add_left]
      exact hiv w hw z hz
    have hch := chnt21_theorem_3_2 hf_bot hf_llsc h0_prox hpos_f
    exact ⟨hch.1, hch.2.1⟩
  have hiii_imp_ii : (VariationalAnalysis.IsStronglyMetricallySubregularAt
          (VariationalAnalysis.innerLimitingSubdiff f) xBar 0 ∧ IsLocalMin f xBar) →
      VariationalAnalysis.IsStronglyMetricallySubregularAt
          (VariationalAnalysis.innerLimitingSubdiff f) xBar 0 ∧
        ∀ w : H, (0 : EReal) ≤
          (⟪A w, w⟫_ℝ : EReal) + VariationalAnalysis.secondSubderiv ψ xBar (-g) w := by
    rintro ⟨hsmr, hmin⟩
    refine ⟨hsmr, fun w ↦ ?_⟩
    rw [← hsd_eq w]
    exact VariationalAnalysis.secondSubderiv_nonneg_of_isLocalMin hf_bot_at hf_top_at hmin w
  have hii_imp_i : (VariationalAnalysis.IsStronglyMetricallySubregularAt
          (VariationalAnalysis.innerLimitingSubdiff f) xBar 0 ∧
        ∀ w : H, (0 : EReal) ≤
          (⟪A w, w⟫_ℝ : EReal) + VariationalAnalysis.secondSubderiv ψ xBar (-g) w) →
      SatisfiesQGC f xBar := by
    rintro ⟨hsmr, hge⟩
    rcases isStronglyMetricallySubregularAt_iff_exists_with.mp hsmr with ⟨κ, hsub⟩
    have hκ_pos : 0 < κ := (isStronglyMetricallySubregularWithAt_iff.mp hsub).2.1
    let r : ℝ := κ⁻¹ / 2
    have hr_mem : r ∈ Set.Ioo (0 : ℝ) κ⁻¹ :=
      ⟨by positivity, half_lt_self (inv_pos.mpr hκ_pos)⟩
    obtain ⟨δ, hδ, hlow⟩ := quadratic_lower_bound_of_secondSubderiv_nonneg hf_bot_at hf_top_at
      (fun w ↦ by rw [hsd_eq w]; exact hge w) hr_mem.1
    exact satisfiesQGC_iff.mpr ⟨r, lemma_4_1_dmn14 hf_bot hf_llsc hsub hr_mem hδ hlow hr_mem⟩
  tfae_have 1 → 5 := hi_imp_v
  tfae_have 5 → 4 := hv_imp_iv
  tfae_have 4 → 3 := hiv_imp_iii
  tfae_have 3 → 2 := hiii_imp_ii
  tfae_have 2 → 1 := hii_imp_i
  tfae_have 1 ↔ 6 := hi_iff_vi
  tfae_finish

/-- Equivalence between quadratic growth and strong metric subregularity plus nonnegativity of the
second subderivative for `φ + ψ`. -/
theorem theorem_4_1_i_iff_ii
    {φ ψ : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hφ_bot : ∀ x, φ x ≠ ⊥)
    (hψ_bot : ∀ x, ψ x ≠ ⊥)
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar g A)
    (hψ_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt ψ x)
    (hstat : -g ∈ VariationalAnalysis.innerLimitingSubdiff ψ xBar)
    (hψ_sc : VariationalAnalysis.IsSubdifferentiallyContinuousAtFor ψ xBar (-g))
    (hψ_prox : VariationalAnalysis.IsProxRegularAtFor ψ xBar (-g))
    (hψ_ted : VariationalAnalysis.IsTwiceEpiDiffAtFor ψ xBar (-g)) :
    SatisfiesQGC (fun x ↦ φ x + ψ x) xBar ↔
      VariationalAnalysis.IsStronglyMetricallySubregularAt
          (VariationalAnalysis.innerLimitingSubdiff (fun x ↦ φ x + ψ x)) xBar 0 ∧
        ∀ w : H, (0 : EReal) ≤
          (⟪A w, w⟫_ℝ : EReal) + VariationalAnalysis.secondSubderiv ψ xBar (-g) w :=
  (theorem_4_1_tfae hφ_bot hψ_bot hφ hψ_lsc hstat hψ_sc hψ_prox hψ_ted).out 1 2

/-- Equivalence between quadratic growth and strong metric subregularity plus local minimality for
`φ + ψ`. -/
theorem theorem_4_1_i_iff_iii
    {φ ψ : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hφ_bot : ∀ x, φ x ≠ ⊥)
    (hψ_bot : ∀ x, ψ x ≠ ⊥)
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar g A)
    (hψ_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt ψ x)
    (hstat : -g ∈ VariationalAnalysis.innerLimitingSubdiff ψ xBar)
    (hψ_sc : VariationalAnalysis.IsSubdifferentiallyContinuousAtFor ψ xBar (-g))
    (hψ_prox : VariationalAnalysis.IsProxRegularAtFor ψ xBar (-g))
    (hψ_ted : VariationalAnalysis.IsTwiceEpiDiffAtFor ψ xBar (-g)) :
    SatisfiesQGC (fun x ↦ φ x + ψ x) xBar ↔
      VariationalAnalysis.IsStronglyMetricallySubregularAt
          (VariationalAnalysis.innerLimitingSubdiff (fun x ↦ φ x + ψ x)) xBar 0 ∧
        IsLocalMin (fun x ↦ φ x + ψ x) xBar :=
  (theorem_4_1_tfae hφ_bot hψ_bot hφ hψ_lsc hstat hψ_sc hψ_prox hψ_ted).out 1 3

/-- Equivalence between quadratic growth and strict positivity of the graphical derivative pairing
for `φ + ψ`. -/
theorem theorem_4_1_i_iff_iv
    {φ ψ : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hφ_bot : ∀ x, φ x ≠ ⊥)
    (hψ_bot : ∀ x, ψ x ≠ ⊥)
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar g A)
    (hψ_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt ψ x)
    (hstat : -g ∈ VariationalAnalysis.innerLimitingSubdiff ψ xBar)
    (hψ_sc : VariationalAnalysis.IsSubdifferentiallyContinuousAtFor ψ xBar (-g))
    (hψ_prox : VariationalAnalysis.IsProxRegularAtFor ψ xBar (-g))
    (hψ_ted : VariationalAnalysis.IsTwiceEpiDiffAtFor ψ xBar (-g)) :
    SatisfiesQGC (fun x ↦ φ x + ψ x) xBar ↔
      ∀ w ≠ 0, ∀ z ∈ VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar (-g) w,
        0 < ⟪A w, w⟫_ℝ + ⟪z, w⟫_ℝ :=
  (theorem_4_1_tfae hφ_bot hψ_bot hφ hψ_lsc hstat hψ_sc hψ_prox hψ_ted).out 1 4

/-- Equivalence between quadratic growth and uniform quadratic positivity of the graphical
derivative pairing for `φ + ψ`. -/
theorem theorem_4_1_i_iff_v
    {φ ψ : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hφ_bot : ∀ x, φ x ≠ ⊥)
    (hψ_bot : ∀ x, ψ x ≠ ⊥)
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar g A)
    (hψ_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt ψ x)
    (hstat : -g ∈ VariationalAnalysis.innerLimitingSubdiff ψ xBar)
    (hψ_sc : VariationalAnalysis.IsSubdifferentiallyContinuousAtFor ψ xBar (-g))
    (hψ_prox : VariationalAnalysis.IsProxRegularAtFor ψ xBar (-g))
    (hψ_ted : VariationalAnalysis.IsTwiceEpiDiffAtFor ψ xBar (-g)) :
    SatisfiesQGC (fun x ↦ φ x + ψ x) xBar ↔
      ∃ c : ℝ, 0 < c ∧ ∀ w : H, ∀ z ∈ VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar (-g) w,
        c * ‖w‖ ^ 2 ≤ ⟪A w, w⟫_ℝ + ⟪z, w⟫_ℝ :=
  (theorem_4_1_tfae hφ_bot hψ_bot hφ hψ_lsc hstat hψ_sc hψ_prox hψ_ted).out 1 5

/-- Equivalence between quadratic growth and strict positivity of the second subderivative on
nonzero directions for `φ + ψ`. -/
theorem theorem_4_1_i_iff_vi
    {φ ψ : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hφ_bot : ∀ x, φ x ≠ ⊥)
    (hψ_bot : ∀ x, ψ x ≠ ⊥)
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar g A)
    (hψ_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt ψ x)
    (hstat : -g ∈ VariationalAnalysis.innerLimitingSubdiff ψ xBar)
    (hψ_sc : VariationalAnalysis.IsSubdifferentiallyContinuousAtFor ψ xBar (-g))
    (hψ_prox : VariationalAnalysis.IsProxRegularAtFor ψ xBar (-g))
    (hψ_ted : VariationalAnalysis.IsTwiceEpiDiffAtFor ψ xBar (-g)) :
    SatisfiesQGC (fun x ↦ φ x + ψ x) xBar ↔
      ∀ w ≠ 0, (0 : EReal) <
        (⟪A w, w⟫_ℝ : EReal) + VariationalAnalysis.secondSubderiv ψ xBar (-g) w :=
  (theorem_4_1_tfae hφ_bot hψ_bot hφ hψ_lsc hstat hψ_sc hψ_prox hψ_ted).out 1 6

/-- Under the standing hypotheses and the quadratic growth condition at `xBar`, the exact quadratic
growth modulus of `φ + ψ` equals `theorem41ModulusInf ψ xBar g A`. -/
theorem theorem_4_1_modulus
    {φ ψ : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hφ_bot : ∀ x, φ x ≠ ⊥)
    (hψ_bot : ∀ x, ψ x ≠ ⊥)
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar g A)
    (hψ_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt ψ x)
    (hstat : -g ∈ VariationalAnalysis.innerLimitingSubdiff ψ xBar)
    (hψ_sc : VariationalAnalysis.IsSubdifferentiallyContinuousAtFor ψ xBar (-g))
    (hψ_prox : VariationalAnalysis.IsProxRegularAtFor ψ xBar (-g))
    (hψ_ted : VariationalAnalysis.IsTwiceEpiDiffAtFor ψ xBar (-g))
    (hqgc : SatisfiesQGC (fun x ↦ φ x + ψ x) xBar) :
    quadraticGrowthModulus (fun x ↦ φ x + ψ x) xBar = theorem41ModulusInf ψ xBar g A := by
  let f : H → EReal := fun x ↦ φ x + ψ x
  have hf_bot : ∀ x, f x ≠ ⊥ := fun x ↦ ereal_add_ne_bot_of_ne_bot (hφ_bot x) (hψ_bot x)
  have hψ_bot_at : ψ xBar ≠ ⊥ := hψ_bot xBar
  have hψ_top_at : ψ xBar ≠ ⊤ :=
    VariationalAnalysis.ne_top_of_mem_limitingSubdiff
      (VariationalAnalysis.mem_innerLimitingSubdiff_iff.mp hstat)
  have hf_llsc : VariationalAnalysis.IsLocallyLowerSemicontinuousAt f xBar :=
    isLocallyLowerSemicontinuousAt_add_of_isExtendedTwiceDiffAt hφ
      hψ_prox.isLocallyLowerSemicontinuousAt
  have h0_prox : (0 : H) ∈ VariationalAnalysis.proximalSubdiff f xBar :=
    zero_mem_proximalSubdiff_add_of_extendedTwiceDiff_proxRegular hφ hψ_prox
  have hiv :=
    (theorem_4_1_i_iff_iv hφ_bot hψ_bot hφ hψ_lsc hstat hψ_sc hψ_prox hψ_ted).mp hqgc
  have hpos_f : ∀ w ≠ 0, ∀ z' ∈ VariationalAnalysis.graphicalDeriv
      (VariationalAnalysis.innerLimitingSubdiff f) xBar 0 w, 0 < ⟪z', w⟫_ℝ := by
    intro w hw z' hz'
    rw [theorem_3_1_graphicalDeriv hφ hψ_lsc w, zero_sub] at hz'
    rcases hz' with ⟨z, hz, rfl⟩
    rw [inner_add_left]
    exact hiv w hw z hz
  have hge : theorem41ModulusInf ψ xBar g A ≤ quadraticGrowthModulus f xBar := by
    rw [theorem41ModulusInf_eq_graphicalDerivInf hφ hψ_lsc]
    exact (chnt21_theorem_3_2 hf_bot hf_llsc h0_prox hpos_f).2.2
  have hle : quadraticGrowthModulus f xBar ≤ theorem41ModulusInf ψ xBar g A := by
    rw [quadraticGrowthModulus_le_iff]
    intro κ hκ
    rcases isStrongLocalMinWith_iff.mp hκ with ⟨_, _, _, γ, hγ, hbound⟩
    rw [le_theorem41ModulusInf_iff]
    intro w hw z hz
    have hge_sd : ((κ * ‖w‖ ^ 2 : ℝ) : EReal) ≤ VariationalAnalysis.secondSubderiv f xBar 0 w :=
      VariationalAnalysis.secondSubderiv_ge_of_quadraticGrowth hγ hbound w
    have hsd_eq : VariationalAnalysis.secondSubderiv f xBar 0 w =
        (⟪A w, w⟫_ℝ : EReal) + VariationalAnalysis.secondSubderiv ψ xBar (-g) w := by
      have h := theorem_3_1_secondSubderiv hφ hψ_bot_at hψ_top_at (vBar := 0) w
      simpa [f, zero_sub, real_inner_comm] using h
    rw [hsd_eq,
      ← VariationalAnalysis.coe_inner_eq_secondSubderiv_of_mem_graphicalDeriv
        hψ_prox hψ_sc hψ_ted hz,
      ← EReal.coe_add] at hge_sd
    have hreal : κ * ‖w‖ ^ 2 ≤ ⟪A w, w⟫_ℝ + ⟪z, w⟫_ℝ := EReal.coe_le_coe_iff.mp hge_sd
    have hnorm_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
    exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hnorm_pos).mpr hreal)
  exact le_antisymm hle hge

/-- Combined second-order characterization of quadratic growth and strong metric subregularity of
the subdifferential together with the exact quadratic growth modulus formula for `φ + ψ`. -/
theorem theorem_4_1
    {φ ψ : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hφ_bot : ∀ x, φ x ≠ ⊥)
    (hψ_bot : ∀ x, ψ x ≠ ⊥)
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar g A)
    (hψ_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt ψ x)
    (hstat : -g ∈ VariationalAnalysis.innerLimitingSubdiff ψ xBar)
    (hψ_sc : VariationalAnalysis.IsSubdifferentiallyContinuousAtFor ψ xBar (-g))
    (hψ_prox : VariationalAnalysis.IsProxRegularAtFor ψ xBar (-g))
    (hψ_ted : VariationalAnalysis.IsTwiceEpiDiffAtFor ψ xBar (-g)) :
    List.TFAE [
      SatisfiesQGC (fun x ↦ φ x + ψ x) xBar,
      VariationalAnalysis.IsStronglyMetricallySubregularAt
          (VariationalAnalysis.innerLimitingSubdiff (fun x ↦ φ x + ψ x)) xBar 0 ∧
        ∀ w : H, (0 : EReal) ≤
          (⟪A w, w⟫_ℝ : EReal) + VariationalAnalysis.secondSubderiv ψ xBar (-g) w,
      VariationalAnalysis.IsStronglyMetricallySubregularAt
          (VariationalAnalysis.innerLimitingSubdiff (fun x ↦ φ x + ψ x)) xBar 0 ∧
        IsLocalMin (fun x ↦ φ x + ψ x) xBar,
      ∀ w ≠ 0, ∀ z ∈ VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar (-g) w,
        0 < ⟪A w, w⟫_ℝ + ⟪z, w⟫_ℝ,
      ∃ c : ℝ, 0 < c ∧ ∀ w : H, ∀ z ∈ VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar (-g) w,
        c * ‖w‖ ^ 2 ≤ ⟪A w, w⟫_ℝ + ⟪z, w⟫_ℝ,
      ∀ w ≠ 0, (0 : EReal) <
        (⟪A w, w⟫_ℝ : EReal) + VariationalAnalysis.secondSubderiv ψ xBar (-g) w
    ] ∧
    (SatisfiesQGC (fun x ↦ φ x + ψ x) xBar →
      quadraticGrowthModulus (fun x ↦ φ x + ψ x) xBar = theorem41ModulusInf ψ xBar g A) :=
  ⟨theorem_4_1_tfae hφ_bot hψ_bot hφ hψ_lsc hstat hψ_sc hψ_prox hψ_ted,
    theorem_4_1_modulus hφ_bot hψ_bot hφ hψ_lsc hstat hψ_sc hψ_prox hψ_ted⟩

end MainTheorem

section Remark41

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Specialization to `φ = 0`: recovers the six-way equivalence and exact quadratic growth
modulus formula for a single subdifferentially continuous, prox-regular, twice epi-differentiable
function `ψ` at a stationary point `0 ∈ ∂ψ(xBar)`. -/
theorem remark_4_1_zero_phi
    {ψ : H → EReal} {xBar : H}
    (hψ_bot : ∀ x, ψ x ≠ ⊥)
    (hstat : (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff ψ xBar)
    (hψ_sc : VariationalAnalysis.IsSubdifferentiallyContinuousAtFor ψ xBar 0)
    (hψ_prox : VariationalAnalysis.IsProxRegularAtFor ψ xBar 0)
    (hψ_ted : VariationalAnalysis.IsTwiceEpiDiffAtFor ψ xBar 0) :
    List.TFAE [
      SatisfiesQGC ψ xBar,
      VariationalAnalysis.IsStronglyMetricallySubregularAt
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar 0 ∧
        ∀ w : H, (0 : EReal) ≤ VariationalAnalysis.secondSubderiv ψ xBar 0 w,
      VariationalAnalysis.IsStronglyMetricallySubregularAt
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar 0 ∧
        IsLocalMin ψ xBar,
      ∀ w ≠ 0, ∀ z ∈ VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar 0 w,
        0 < ⟪z, w⟫_ℝ,
      ∃ c : ℝ, 0 < c ∧ ∀ w : H, ∀ z ∈ VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar 0 w,
        c * ‖w‖ ^ 2 ≤ ⟪z, w⟫_ℝ,
      ∀ w ≠ 0, (0 : EReal) < VariationalAnalysis.secondSubderiv ψ xBar 0 w
    ] ∧
    (SatisfiesQGC ψ xBar → quadraticGrowthModulus ψ xBar = graphicalDerivInf ψ xBar) := by
  have hψ_bot_at : ψ xBar ≠ ⊥ := hψ_bot xBar
  have hψ_top_at : ψ xBar ≠ ⊤ :=
    VariationalAnalysis.ne_top_of_mem_limitingSubdiff
      (VariationalAnalysis.mem_innerLimitingSubdiff_iff.mp hstat)
  have hψ_llsc : VariationalAnalysis.IsLocallyLowerSemicontinuousAt ψ xBar :=
    hψ_prox.isLocallyLowerSemicontinuousAt
  have h0_prox : (0 : H) ∈ VariationalAnalysis.proximalSubdiff ψ xBar :=
    VariationalAnalysis.mem_proximalSubdiff_of_isProxRegularAtFor hψ_prox
  have hi_iff_vi : SatisfiesQGC ψ xBar ↔
      ∀ w ≠ 0, (0 : EReal) < VariationalAnalysis.secondSubderiv ψ xBar 0 w := by
    have hq := VariationalAnalysis.quadraticGrowth_iff_secondSubderiv_pos hψ_bot_at hψ_top_at
    rw [← hq, satisfiesQGC_iff]
    constructor
    · rintro ⟨κ, hκ⟩
      rcases isStrongLocalMinWith_iff.mp hκ with ⟨_, _, hκ_pos, γ, hγ, hbound⟩
      exact ⟨κ, hκ_pos, γ, hγ, hbound⟩
    · rintro ⟨κ, hκ_pos, γ, hγ, hbound⟩
      exact ⟨κ, isStrongLocalMinWith_iff.mpr ⟨hψ_bot_at, hψ_top_at, hκ_pos, γ, hγ, hbound⟩⟩
  have hi_imp_v : SatisfiesQGC ψ xBar →
      ∃ c : ℝ, 0 < c ∧ ∀ w : H, ∀ z ∈ VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar 0 w,
        c * ‖w‖ ^ 2 ≤ ⟪z, w⟫_ℝ := by
    intro hqgc
    rcases satisfiesQGC_iff.mp hqgc with ⟨κ, hκ⟩
    rcases isStrongLocalMinWith_iff.mp hκ with ⟨_, _, hκ_pos, γ, hγ, hbound⟩
    refine ⟨κ, hκ_pos, fun w z hz ↦ ?_⟩
    have hge_sd : ((κ * ‖w‖ ^ 2 : ℝ) : EReal) ≤ VariationalAnalysis.secondSubderiv ψ xBar 0 w :=
      VariationalAnalysis.secondSubderiv_ge_of_quadraticGrowth hγ hbound w
    rw [← VariationalAnalysis.coe_inner_eq_secondSubderiv_of_mem_graphicalDeriv
      hψ_prox hψ_sc hψ_ted hz] at hge_sd
    exact EReal.coe_le_coe_iff.mp hge_sd
  have hv_imp_iv : (∃ c : ℝ, 0 < c ∧ ∀ w : H, ∀ z ∈ VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar 0 w,
        c * ‖w‖ ^ 2 ≤ ⟪z, w⟫_ℝ) →
      ∀ w ≠ 0, ∀ z ∈ VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar 0 w,
        0 < ⟪z, w⟫_ℝ := by
    rintro ⟨c, hc, hle⟩ w hw z hz
    exact lt_of_lt_of_le (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hw))) (hle w z hz)
  have hiv_imp_iii : (∀ w ≠ 0, ∀ z ∈ VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar 0 w,
        0 < ⟪z, w⟫_ℝ) →
      VariationalAnalysis.IsStronglyMetricallySubregularAt
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar 0 ∧ IsLocalMin ψ xBar := by
    intro hiv
    have hch := chnt21_theorem_3_2 hψ_bot hψ_llsc h0_prox hiv
    exact ⟨hch.1, hch.2.1⟩
  have hiii_imp_ii : (VariationalAnalysis.IsStronglyMetricallySubregularAt
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar 0 ∧ IsLocalMin ψ xBar) →
      VariationalAnalysis.IsStronglyMetricallySubregularAt
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar 0 ∧
        ∀ w : H, (0 : EReal) ≤ VariationalAnalysis.secondSubderiv ψ xBar 0 w := by
    rintro ⟨hsmr, hmin⟩
    exact ⟨hsmr, fun w ↦
      VariationalAnalysis.secondSubderiv_nonneg_of_isLocalMin hψ_bot_at hψ_top_at hmin w⟩
  have hii_imp_i : (VariationalAnalysis.IsStronglyMetricallySubregularAt
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar 0 ∧
        ∀ w : H, (0 : EReal) ≤ VariationalAnalysis.secondSubderiv ψ xBar 0 w) →
      SatisfiesQGC ψ xBar := by
    rintro ⟨hsmr, hge⟩
    rcases isStronglyMetricallySubregularAt_iff_exists_with.mp hsmr with ⟨κ, hsub⟩
    have hκ_pos : 0 < κ := (isStronglyMetricallySubregularWithAt_iff.mp hsub).2.1
    let r : ℝ := κ⁻¹ / 2
    have hr_mem : r ∈ Set.Ioo (0 : ℝ) κ⁻¹ :=
      ⟨by positivity, half_lt_self (inv_pos.mpr hκ_pos)⟩
    obtain ⟨δ, hδ, hlow⟩ :=
      quadratic_lower_bound_of_secondSubderiv_nonneg hψ_bot_at hψ_top_at hge hr_mem.1
    exact satisfiesQGC_iff.mpr ⟨r, lemma_4_1_dmn14 hψ_bot hψ_llsc hsub hr_mem hδ hlow hr_mem⟩
  have htfae : List.TFAE [
      SatisfiesQGC ψ xBar,
      VariationalAnalysis.IsStronglyMetricallySubregularAt
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar 0 ∧
        ∀ w : H, (0 : EReal) ≤ VariationalAnalysis.secondSubderiv ψ xBar 0 w,
      VariationalAnalysis.IsStronglyMetricallySubregularAt
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar 0 ∧
        IsLocalMin ψ xBar,
      ∀ w ≠ 0, ∀ z ∈ VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar 0 w,
        0 < ⟪z, w⟫_ℝ,
      ∃ c : ℝ, 0 < c ∧ ∀ w : H, ∀ z ∈ VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar 0 w,
        c * ‖w‖ ^ 2 ≤ ⟪z, w⟫_ℝ,
      ∀ w ≠ 0, (0 : EReal) < VariationalAnalysis.secondSubderiv ψ xBar 0 w
    ] := by
    tfae_have 1 → 5 := hi_imp_v
    tfae_have 5 → 4 := hv_imp_iv
    tfae_have 4 → 3 := hiv_imp_iii
    tfae_have 3 → 2 := hiii_imp_ii
    tfae_have 2 → 1 := hii_imp_i
    tfae_have 1 ↔ 6 := hi_iff_vi
    tfae_finish
  refine ⟨htfae, fun hqgc ↦ ?_⟩
  have hiv := (htfae.out 1 4).mp hqgc
  have hge : graphicalDerivInf ψ xBar ≤ quadraticGrowthModulus ψ xBar :=
    (chnt21_theorem_3_2 hψ_bot hψ_llsc h0_prox hiv).2.2
  have hle : quadraticGrowthModulus ψ xBar ≤ graphicalDerivInf ψ xBar := by
    rw [quadraticGrowthModulus_le_iff]
    intro κ hκ
    rcases isStrongLocalMinWith_iff.mp hκ with ⟨_, _, _, γ, hγ, hbound⟩
    rw [le_graphicalDerivInf_iff]
    intro w hw z hz
    have hge_sd : ((κ * ‖w‖ ^ 2 : ℝ) : EReal) ≤ VariationalAnalysis.secondSubderiv ψ xBar 0 w :=
      VariationalAnalysis.secondSubderiv_ge_of_quadraticGrowth hγ hbound w
    rw [← VariationalAnalysis.coe_inner_eq_secondSubderiv_of_mem_graphicalDeriv
      hψ_prox hψ_sc hψ_ted hz] at hge_sd
    have hreal : κ * ‖w‖ ^ 2 ≤ ⟪z, w⟫_ℝ := EReal.coe_le_coe_iff.mp hge_sd
    have hnorm_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
    exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hnorm_pos).mpr hreal)
  exact le_antisymm hle hge

end Remark41

end Papers.arxiv_2109_03399

end
