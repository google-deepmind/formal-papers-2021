module

public import Papers.arxiv_2108_06627.CompactMethod

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

/-!
# Second-Order Comparison Interpolation for the Compact Variable-Coefficient FEM

Formalization of the comparison interpolant `v_h^{new}` and its `O(h²)` `H¹` interpolation error
bound in Section 4 (lines 293–301) of Baiying Dong and Zhilin Li, *A simple third
order compact finite element method for 1D BVP* (`arXiv:2108.06627v1`,
https://arxiv.org/abs/2108.06627):

* Comparison interpolant `v_h^{new} = \psi_f + \sum_{i=1}^N u(x_i) \tilde{\phi}_i`
  (`compactComparisonInterpH10`) in `\psi_f + V_h^{new}`.
* `O(h²)` `H¹` interpolation error bound (`norm_sub_compactComparisonInterpH10_le`) for
  `H³(x_l, x_r)` solutions of the Sturm–Liouville BVP.

## Main declarations

* `compactComparisonInterpH10`, `compactComparisonInterpH10_sub_sourceBubbleH10_mem`,
  `norm_sub_compactComparisonInterpH10_le`.

## Source correspondence

* `Third_order_1D_FEM_v1.tex` (`arXiv:2108.06627v1`), Section 4
  (lines 293–301).
-/

public section

noncomputable section

namespace Papers.arxiv_2108_06627

open FiniteElement Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Interval NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

section CompactInterpolation
/-- Comparison interpolant `v_h^{new} = \psi_f + \sum_{i=1}^N u(x_i) \tilde{\phi}_i`
(Section 4, lines 294–297). -/
def compactComparisonInterpH10 {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3) :
    W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
  sourceBubbleH10 hlr hβ₀ hβ_ge hβ_cd hB F hmesh +
    ∑ i : Fin N, h3Rep hlr u (mesh i.succ.castSucc) •
      modifiedBasisH10 hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh i

/-- `compactComparisonInterpH10 - sourceBubbleH10` lies in `modifiedDirichletSubmodule`. -/
theorem compactComparisonInterpH10_sub_sourceBubbleH10_mem {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3) :
    compactComparisonInterpH10 hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ F hmesh u -
      sourceBubbleH10 hlr hβ₀ hβ_ge hβ_cd hB F hmesh ∈
      modifiedDirichletSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh := by
  dsimp only [compactComparisonInterpH10]
  rw [add_sub_cancel_left]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma w1p_gradient_eq_of_value_ae_eq {xl xr : ℝ}
    {R₁ R₂ : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (h : (W1p.value R₁ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)] W1p.value R₂) :
    W1p.gradient R₁ = W1p.gradient R₂ :=
  congrArg W1p.gradient (W1p.ext_value (Lp.ext h))

private lemma memLp_two_of_integrableOn_sq {s : Set ℝ} {g : ℝ → ℝ}
    (hg_aesm : AEStronglyMeasurable g (volume.restrict s))
    (hg_sq : IntegrableOn (fun x ↦ (g x) ^ 2) s volume) :
    MemLp g 2 (volume.restrict s) :=
  (memLp_two_iff_integrable_sq hg_aesm).2 hg_sq

private lemma integral_sq_le_three_of_ae {s : Set ℝ} {f g₁ g₂ g₃ : ℝ → ℝ}
    (hf : IntegrableOn (fun x ↦ (f x) ^ 2) s volume)
    (hg₁ : IntegrableOn (fun x ↦ (g₁ x) ^ 2) s volume)
    (hg₂ : IntegrableOn (fun x ↦ (g₂ x) ^ 2) s volume)
    (hg₃ : IntegrableOn (fun x ↦ (g₃ x) ^ 2) s volume)
    (hae : f =ᵐ[volume.restrict s] fun x ↦ g₁ x + g₂ x + g₃ x) :
    ∫ x in s, (f x) ^ 2 ≤
      3 * (∫ x in s, (g₁ x) ^ 2) + 3 * (∫ x in s, (g₂ x) ^ 2) + 3 * (∫ x in s, (g₃ x) ^ 2) := by
  have hint_rhs : IntegrableOn (fun x ↦
      3 * (g₁ x) ^ 2 + 3 * (g₂ x) ^ 2 + 3 * (g₃ x) ^ 2) s volume :=
    ((hg₁.const_mul 3).add (hg₂.const_mul 3)).add (hg₃.const_mul 3)
  have hmono := integral_mono_ae hf hint_rhs (hae.mono fun x hx ↦ by
    dsimp only; rw [hx]
    nlinarith [sq_nonneg (g₁ x - g₂ x), sq_nonneg (g₂ x - g₃ x), sq_nonneg (g₃ x - g₁ x)])
  rw [MeasureTheory.integral_add, MeasureTheory.integral_add, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
  · exact hmono
  · exact hg₁.const_mul 3
  · exact hg₂.const_mul 3
  · exact (hg₁.const_mul 3).add (hg₂.const_mul 3)
  · exact hg₃.const_mul 3

private lemma integral_sq_le_four_of_ae {s : Set ℝ} {f g₁ g₂ g₃ g₄ : ℝ → ℝ}
    (hf : IntegrableOn (fun x ↦ (f x) ^ 2) s volume)
    (hg₁ : IntegrableOn (fun x ↦ (g₁ x) ^ 2) s volume)
    (hg₂ : IntegrableOn (fun x ↦ (g₂ x) ^ 2) s volume)
    (hg₃ : IntegrableOn (fun x ↦ (g₃ x) ^ 2) s volume)
    (hg₄ : IntegrableOn (fun x ↦ (g₄ x) ^ 2) s volume)
    (hae : f =ᵐ[volume.restrict s] fun x ↦ g₁ x + g₂ x + g₃ x + g₄ x) :
    ∫ x in s, (f x) ^ 2 ≤
      4 * (∫ x in s, (g₁ x) ^ 2) + 4 * (∫ x in s, (g₂ x) ^ 2) +
      4 * (∫ x in s, (g₃ x) ^ 2) + 4 * (∫ x in s, (g₄ x) ^ 2) := by
  have hint_rhs : IntegrableOn (fun x ↦
      4 * (g₁ x) ^ 2 + 4 * (g₂ x) ^ 2 + 4 * (g₃ x) ^ 2 + 4 * (g₄ x) ^ 2) s volume :=
    (((hg₁.const_mul 4).add (hg₂.const_mul 4)).add (hg₃.const_mul 4)).add (hg₄.const_mul 4)
  have hmono := integral_mono_ae hf hint_rhs (hae.mono fun x hx ↦ by
    dsimp only; rw [hx]
    nlinarith [sq_nonneg ((g₁ x + g₂ x) - (g₃ x + g₄ x)),
      sq_nonneg (g₁ x - g₂ x), sq_nonneg (g₃ x - g₄ x)])
  rw [MeasureTheory.integral_add, MeasureTheory.integral_add, MeasureTheory.integral_add,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
  · exact hmono
  · exact hg₁.const_mul 4
  · exact hg₂.const_mul 4
  · exact (hg₁.const_mul 4).add (hg₂.const_mul 4)
  · exact hg₃.const_mul 4
  · exact ((hg₁.const_mul 4).add (hg₂.const_mul 4)).add (hg₃.const_mul 4)
  · exact hg₄.const_mul 4

private lemma integral_mul_sq_le_of_ae_bound {s : Set ℝ} {M : ℝ}
    {c g : ℝ → ℝ}
    (hg : IntegrableOn (fun x ↦ (g x) ^ 2) s volume)
    (hcg : IntegrableOn (fun x ↦ (c x * g x) ^ 2) s volume)
    (hc : ∀ᵐ x ∂volume.restrict s, |c x| ≤ M) :
    ∫ x in s, (c x * g x) ^ 2 ≤ M ^ 2 * ∫ x in s, (g x) ^ 2 := by
  have hmono := integral_mono_ae hcg (hg.const_mul (M ^ 2)) (hc.mono fun x hx ↦ by
    dsimp only
    have hsq : (c x) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    calc
      (c x * g x) ^ 2 = (c x) ^ 2 * (g x) ^ 2 := by ring
      _ ≤ M ^ 2 * (g x) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _))
  rwa [MeasureTheory.integral_const_mul] at hmono

private lemma abs_half_bubble_le {N : ℕ} {mesh : Fin (N + 2) → ℝ}
    (hmono : StrictMono mesh) (k : Fin (N + 1)) {x : ℝ}
    (hx : x ∈ Ioo (mesh k.castSucc) (mesh k.succ)) :
    |(1 / 2 : ℝ) * ((x - mesh k.castSucc) * (x - mesh k.succ))| ≤
      subdivisionMeshSize mesh ^ 2 := by
  have hnonpos : (x - mesh k.castSucc) * (x - mesh k.succ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hx.1.le) (sub_nonpos.2 hx.2.le)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonpos hnonpos]
  have hba_nn : 0 ≤ mesh k.succ - mesh k.castSucc :=
    sub_nonneg.2 (hmono.monotone k.castSucc_le_succ)
  have hba_le := cell_sub_le_subdivisionMeshSize mesh k
  have hnn := subdivisionMeshSize_nonneg hmono.monotone
  nlinarith [sq_nonneg (2 * x - mesh k.castSucc - mesh k.succ),
    sq_nonneg (mesh k.succ - mesh k.castSucc)]

private lemma abs_half_bubbleDeriv_le {N : ℕ} {mesh : Fin (N + 2) → ℝ}
    (hmono : StrictMono mesh) (k : Fin (N + 1)) {x : ℝ}
    (hx : x ∈ Ioo (mesh k.castSucc) (mesh k.succ)) :
    |(1 / 2 : ℝ) * (2 * x - mesh k.castSucc - mesh k.succ)| ≤ subdivisionMeshSize mesh := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 := abs_deriv_subdivisionCellBubble_le k hx
  have h2 := cell_sub_le_subdivisionMeshSize mesh k
  have hnn := subdivisionMeshSize_nonneg hmono.monotone
  linarith

private lemma cell_interval_bounds {N : ℕ} {xl xr : ℝ}
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (k : Fin (N + 1)) :
    mesh k.castSucc < mesh k.succ ∧
    Icc (mesh k.castSucc) (mesh k.succ) ⊆ Icc xl xr ∧
    Ioo (mesh k.castSucc) (mesh k.succ) ⊆ Ioo xl xr :=
  ⟨hmesh.apply_castSucc_lt_succ k,
   Icc_subset_Icc (hmesh.isIntervalSubdivision.mem_Icc k.castSucc).1
     (hmesh.isIntervalSubdivision.mem_Icc k.succ).2,
   Ioo_subset_Ioo (hmesh.isIntervalSubdivision.mem_Icc k.castSucc).1
     (hmesh.isIntervalSubdivision.mem_Icc k.succ).2⟩

private lemma cell_h2_interp_bounds {N : ℕ} {xl xr : ℝ}
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {w w₁ w₂ : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Icc xl xr))
    (hw₁_cont : ContinuousOn w₁ (Icc xl xr))
    (hw₂_lp : MemLp w₂ 2 (volume.restrict (Ioo xl xr)))
    (hftc₁ : ∀ s ∈ Icc xl xr, ∀ t ∈ Icc xl xr, w t - w s = ∫ r in s..t, w₁ r)
    (hftc₂ : ∀ s ∈ Icc xl xr, ∀ t ∈ Icc xl xr, w₁ t - w₁ s = ∫ r in s..t, w₂ r)
    (k : Fin (N + 1)) :
    let a := mesh k.castSucc
    let b := mesh k.succ
    let wI := Real.endpointLinearInterp a b w
    let wI' := (w b - w a) / (b - a)
    IntegrableOn (fun x ↦ (w₁ x - wI') ^ 2) (Ioo a b) volume ∧
    IntegrableOn (fun x ↦ (w x - wI x) ^ 2) (Ioo a b) volume ∧
    (∫ x in Ioo a b, (w₁ x - wI') ^ 2) ≤
      subdivisionMeshSize mesh ^ 2 * ∫ r in Ioo a b, (w₂ r) ^ 2 ∧
    (∫ x in Ioo a b, (w x - wI x) ^ 2) ≤
      (xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 2 * ∫ r in Ioo a b, (w₂ r) ^ 2 := by
  dsimp only
  set a := mesh k.castSucc
  set b := mesh k.succ
  obtain ⟨hk_lt0, hk_sub, hk_Ioo⟩ := cell_interval_bounds hmesh k
  have hk_lt : a < b := hk_lt0
  set wI := Real.endpointLinearInterp a b w
  set wI' := (w b - w a) / (b - a)
  have hftc_w : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      (w t - wI t) - (w s - wI s) = ∫ r in s..t, (w₁ r - wI') := fun s hs t ht ↦ by
    have hI : IntervalIntegrable w₁ volume s t :=
      (hw₁_cont.mono (uIcc_subset_Icc (hk_sub hs) (hk_sub ht))).intervalIntegrable
    rw [intervalIntegral.integral_sub hI intervalIntegrable_const,
      ← hftc₁ s (hk_sub hs) t (hk_sub ht), intervalIntegral.integral_const, smul_eq_mul]
    simp only [wI, wI', Real.endpointLinearInterp_def]
    field_simp [hk_lt.ne']; ring
  have hftc_w1 : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      (w₁ t - wI') - (w₁ s - wI') = ∫ r in s..t, w₂ r := fun s hs t ht ↦ by
    have hsub : (w₁ t - wI') - (w₁ s - wI') = w₁ t - w₁ s := by ring
    rw [hsub]; exact hftc₂ s (hk_sub hs) t (hk_sub ht)
  have hint1 : IntegrableOn (fun x ↦ (w₁ x - wI') ^ 2) (Ioo a b) volume :=
    (((hw₁_cont.sub continuousOn_const).mono hk_sub).pow 2).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hint2 : IntegrableOn (fun x ↦ (w x - wI x) ^ 2) (Ioo a b) volume :=
    (((hw_cont.sub (Real.continuous_endpointLinearInterp a b w).continuousOn).mono hk_sub).pow 2
      ).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hb1 : ∫ x in Ioo a b, (w₁ x - wI') ^ 2 ≤
      subdivisionMeshSize mesh ^ 2 * ∫ r in Ioo a b, (w₂ r) ^ 2 := by
    have hloc := zero_endpoint_deriv_l2_sq_le hk_lt
      (by simp [wI]) (by simp [wI, Real.endpointLinearInterp_right hk_lt.ne])
      ((hw₁_cont.sub continuousOn_const).mono hk_sub)
      hftc_w (hw₂_lp.mono_measure (Measure.restrict_mono hk_Ioo le_rfl)) hftc_w1
    exact hloc.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.2 hk_lt.le) (cell_sub_le_subdivisionMeshSize mesh k) 2)
      (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _))
  have hb2 : ∫ x in Ioo a b, (w x - wI x) ^ 2 ≤
      (xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 2 * ∫ r in Ioo a b, (w₂ r) ^ 2 := by
    have hloc := zero_endpoint_value_l2_sq_le hk_lt
      ((hw_cont.sub (Real.continuous_endpointLinearInterp a b w).continuousOn).mono hk_sub)
      (by simp) (by simp [Real.endpointLinearInterp_right hk_lt.ne])
      hftc_w (hw₂_lp.mono_measure (Measure.restrict_mono hk_Ioo le_rfl)) hftc_w1
    have hba4 : (b - a) ^ 4 ≤ (xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 2 := by
      have hh_le := subdivisionMeshSize_le_length hmesh.isIntervalSubdivision
      calc
        (b - a) ^ 4 = (b - a) ^ 2 * (b - a) ^ 2 := by ring
        _ ≤ (xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (sub_nonneg.2 hk_lt.le)
              ((cell_sub_le_subdivisionMeshSize mesh k).trans hh_le) 2)
            (pow_le_pow_left₀ (sub_nonneg.2 hk_lt.le) (cell_sub_le_subdivisionMeshSize mesh k) 2)
            (sq_nonneg _) (sq_nonneg _)
    exact hloc.trans (mul_le_mul_of_nonneg_right hba4
      (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _))
  exact ⟨hint1, hint2, hb1, hb2⟩

private lemma abs_endpointLinearInterp_le_of_bound {a b M : ℝ} (hab : a ≤ b) {w : ℝ → ℝ}
    (hwa : |w a| ≤ M) (hwb : |w b| ≤ M) {x : ℝ} (hx : x ∈ Icc a b) :
    |Real.endpointLinearInterp a b w x| ≤ M := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hxa : x = a := le_antisymm hx.2 hx.1; subst hxa
    simpa [Real.endpointLinearInterp_def] using hwa
  · have hba : 0 < b - a := sub_pos.2 hlt
    have h1 : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.2 hx.2) hba.le
    have h2 : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.2 hx.1) hba.le
    have hsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by field_simp [hba.ne']; ring
    have heq : Real.endpointLinearInterp a b w x =
        ((b - x) / (b - a)) * w a + ((x - a) / (b - a)) * w b := by
      simp only [Real.endpointLinearInterp_def]; field_simp [hba.ne']; ring
    rw [heq]
    calc
      |((b - x) / (b - a)) * w a + ((x - a) / (b - a)) * w b|
          ≤ |((b - x) / (b - a)) * w a| + |((x - a) / (b - a)) * w b| := abs_add_le _ _
      _ = ((b - x) / (b - a)) * |w a| + ((x - a) / (b - a)) * |w b| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
      _ ≤ ((b - x) / (b - a)) * M + ((x - a) / (b - a)) * M :=
        add_le_add (mul_le_mul_of_nonneg_left hwa h1) (mul_le_mul_of_nonneg_left hwb h2)
      _ = M := by rw [← add_mul, hsum, one_mul]

private lemma abs_slope_le_of_ftc {a b M : ℝ} (hab : a < b) {w w₁ : ℝ → ℝ}
    (hw₁_cont : ContinuousOn w₁ (Icc a b))
    (hftc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w t - w s = ∫ r in s..t, w₁ r)
    (hw₁_bdd : ∀ r ∈ Icc a b, |w₁ r| ≤ M) :
    |(w b - w a) / (b - a)| ≤ M := by
  have hba : 0 < b - a := sub_pos.2 hab
  rw [hftc a (left_mem_Icc.2 hab.le) b (right_mem_Icc.2 hab.le), abs_div, abs_of_pos hba]
  have hint : |∫ r in a..b, w₁ r| ≤ ∫ r in a..b, |w₁ r| :=
    intervalIntegral.abs_integral_le_integral_abs hab.le
  have hmono : ∫ r in a..b, |w₁ r| ≤ ∫ _ in a..b, M :=
    intervalIntegral.integral_mono_on hab.le
      (((hw₁_cont.mono (uIcc_of_le hab.le).subset).norm.congr
        fun r _ ↦ Real.norm_eq_abs _).intervalIntegrable)
      intervalIntegrable_const hw₁_bdd
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  exact (div_le_div_of_nonneg_right (hint.trans hmono) hba.le).trans_eq (by field_simp [hba.ne'])

private lemma norm_value_sub_compactComparisonInterpH10_le {xl xr β₀ : ℝ} {β q f : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    (hF : W1p.value F =ᵐ[volume.restrict (Ioo xl xr)] f)
    (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3)
    (hu : IsSturmLiouvilleWeakSol xl xr β q f (Wkp.firstOrder 2 u)) :
    ∃ C_val > 0, ∀ {N : ℕ} {mesh : Fin (N + 2) → ℝ}
      (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr),
      ‖Wkp.value 3 u - W1p.value (compactComparisonInterpH10 hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ
        F hmesh u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)‖ ≤
        C_val * subdivisionMeshSize mesh ^ 2 := by
  obtain ⟨_, _, Mβ, hMβ0, hMβ⟩ := exists_w1p_and_memLp_top_deriv_div_self hlr hβ₀ hβ_cd hB hβ_ge
  obtain ⟨Mq, hMq0, hMq⟩ := exists_abs_le_of_continuousOn_of_exists_w1p hlr hq_cont hQ
  set Mq' : ℝ := Mq / β₀
  have hMq'0 : 0 ≤ Mq' := div_nonneg hMq0 hβ₀.le
  have hMq' : ∀ x ∈ Ioo xl xr, |q x / β x| ≤ Mq' := fun x hx ↦ by
    rw [abs_div, abs_of_pos (hβ₀.trans_le (hβ_ge x hx))]
    exact div_le_div₀ hMq0 (hMq x hx) hβ₀ (hβ_ge x hx)
  set C_val : ℝ := Real.sqrt (3 * ((xr - xl) ^ 2 * ‖u‖ ^ 2 + Mβ ^ 2 * (xr - xl) ^ 2 * ‖u‖ ^ 2 +
    Mq' ^ 2 * (xr - xl) ^ 4 * ‖u‖ ^ 2) + 1)
  refine ⟨C_val, by positivity, fun {N} {mesh} hmesh ↦ ?_⟩
  have hβ_inf := memLp_top_of_contDiffOn_of_exists_wkp_two hlr hβ_cd hB
  have hq_inf := memLp_top_of_continuousOn_of_exists_w1p hlr hq_cont hQ
  have hf_lp : MemLp f 2 (volume.restrict (Ioo xl xr)) := (Lp.memLp (W1p.value F)).ae_eq hF
  have hode := h3Deriv2Rep_ae_eq_of_isSturmLiouvilleWeakSol hlr hβ₀ hβ_ge hβ_cd hβ_inf hq_inf
    hf_lp hu
  set u₀ : ℝ → ℝ := h3Rep hlr u
  set u₁ : ℝ → ℝ := h3Deriv1Rep hlr u
  set u₂ : ℝ → ℝ := h3Deriv2Rep hlr u
  set u₃ : ℝ → ℝ := fun x ↦ W1p.gradient (wkpThreeSecondDerivW1p xl xr u) x
  have hu₀_xl : u₀ xl = 0 := h3Rep_left_eq_zero hlr (isSturmLiouvilleWeakSol_iff.1 hu).1
  have hu₀_xr : u₀ xr = 0 := h3Rep_right_eq_zero hlr (isSturmLiouvilleWeakSol_iff.1 hu).1
  have hu₃_lp : MemLp u₃ 2 (volume.restrict (Ioo xl xr)) :=
    Lp.memLp (W1p.gradient (wkpThreeSecondDerivW1p xl xr u))
  have hu₂_lp : MemLp u₂ 2 (volume.restrict (Ioo xl xr)) :=
    memLp_two_of_integrableOn_sq
      (((continuous_h3Deriv2Rep hlr u).continuousOn.mono Ioo_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioo)
      (((continuous_h3Deriv2Rep hlr u).continuousOn.pow 2).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self)
  have hv_ae : ((Wkp.value 3 u - W1p.value (compactComparisonInterpH10 hlr hβ₀ hβ_ge hβ_cd hB
      hq_cont hQ F hmesh u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
      Lp ℝ 2 (volume.restrict (Ioo xl xr))) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)]
      fun x ↦ u₀ x - (sourceBubbleFun β f mesh x +
        ∑ i : Fin N, u₀ (mesh i.succ.castSucc) * modifiedHatBasisFun β q mesh i x) := by
    have hsum_val : W1p.value (compactComparisonInterpH10 hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ F hmesh
        u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) =
        W1p.value (sourceBubbleH10 hlr hβ₀ hβ_ge hβ_cd hB F hmesh :
          W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) +
        ∑ i : Fin N, u₀ (mesh i.succ.castSucc) •
          W1p.value (modifiedBasisH10 hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh i :
            W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) := by
      rw [compactComparisonInterpH10, ← W1p.valueL_apply, Submodule.coe_add, Submodule.coe_sum,
        map_add, map_sum, W1p.valueL_apply]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Submodule.coe_smul, map_smul, W1p.valueL_apply]
    rw [hsum_val]
    filter_upwards [Lp.coeFn_sub (Wkp.value 3 u) _,
      Lp.coeFn_add (W1p.value (sourceBubbleH10 hlr hβ₀ hβ_ge hβ_cd hB F hmesh :
        W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)) _,
      value_ae_eq_h3Rep hlr u, value_sourceBubbleH10_ae hlr hβ₀ hβ_ge hβ_cd hB hF hmesh,
      coeFn_sum_smul_ae _ _ _ (value_modifiedBasisH10_ae hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh)]
      with x hsub hadd h0 h1 h2
    rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, h0, h1, h2]
  have hh_nn := subdivisionMeshSize_nonneg hmesh.strictMono.monotone
  have hh_le := subdivisionMeshSize_le_length hmesh.isIntervalSubdivision
  have hu3_sum : (∑ k : Fin (N + 1), ∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (u₃ r) ^ 2) ≤
      ‖u‖ ^ 2 := by
    rw [← setIntegral_Ioo_eq_sum_cell_integral hmesh hu₃_lp.integrable_sq]
    have hsq : ∫ r in Ioo xl xr, (u₃ r) ^ 2 =
        ‖W1p.gradient (wkpThreeSecondDerivW1p xl xr u)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [u₃]; rw [RCLike.inner_apply, conj_trivial, sq]
    rw [hsq]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_wkpThreeSecondDerivW1p_le u) 2
  have hu2_sum : (∑ k : Fin (N + 1), ∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (u₂ r) ^ 2) ≤
      ‖u‖ ^ 2 := by
    rw [← setIntegral_Ioo_eq_sum_cell_integral hmesh hu₂_lp.integrable_sq]
    have hsq : ∫ r in Ioo xl xr, (u₂ r) ^ 2 =
        ‖W1p.value (wkpThreeSecondDerivW1p xl xr u)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ((value_wkpThreeSecondDerivW1p_ae_eq_h3Deriv2Rep hlr u).mono
        fun x hx ↦ ?_)
      dsimp only [u₂]; rw [RCLike.inner_apply, conj_trivial, hx, sq]
    rw [hsq]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_value_wkpThreeSecondDerivW1p_le u) 2
  have hcell : ∀ k : Fin (N + 1),
      (∫ x in Ioo (mesh k.castSucc) (mesh k.succ),
        (u₀ x - (sourceBubbleFun β f mesh x +
          ∑ i : Fin N, u₀ (mesh i.succ.castSucc) * modifiedHatBasisFun β q mesh i x)) ^ 2) ≤
      3 * (xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 4 *
        (∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (u₃ r) ^ 2) +
      3 * (Mβ ^ 2 * (xr - xl) ^ 2 + Mq' ^ 2 * (xr - xl) ^ 4) * subdivisionMeshSize mesh ^ 4 *
        (∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (u₂ r) ^ 2) := by
    intro k
    set a := mesh k.castSucc
    set b := mesh k.succ
    obtain ⟨hk_lt, hk_sub, hk_Ioo⟩ := cell_interval_bounds hmesh k
    set uI := Real.endpointLinearInterp a b u₀
    set uI' := (u₀ b - u₀ a) / (b - a)
    obtain ⟨hint_d, hint_v, hb_d, hb_v⟩ := cell_h2_interp_bounds hmesh
      (continuous_h3Rep hlr u).continuousOn (continuous_h3Deriv1Rep hlr u).continuousOn
      hu₂_lp (fun s hs t ht ↦ h3Rep_sub_eq_intervalIntegral hlr u hs ht)
      (fun s hs t ht ↦ h3Deriv1Rep_sub_eq_intervalIntegral hlr u hs ht) k
    have hid_ae : (fun x ↦ u₀ x - (sourceBubbleFun β f mesh x +
        ∑ i : Fin N, u₀ (mesh i.succ.castSucc) * modifiedHatBasisFun β q mesh i x)) =ᵐ[
        volume.restrict (Ioo a b)]
        fun x ↦ (u₀ x - uI x - (1 / 2 : ℝ) * ((x - a) * (x - b)) * u₂ x) +
          ((-(1 / 2 : ℝ) * ((x - a) * (x - b)) * (deriv β x / β x)) * (u₁ x - uI')) +
          (((1 / 2 : ℝ) * ((x - a) * (x - b)) * (q x / β x)) * (u₀ x - uI x)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae_restrict_of_subset hk_Ioo hode] with x hx hx_ode
      have hxIcc := Ioo_subset_Icc_self hx
      have hbub := subdivisionCellBubble_eq_on_cell hmesh.strictMono k hxIcc
      have hhat := sum_interior_hatBasis_eq_endpointLinearInterp hmesh hu₀_xl hu₀_xr k hxIcc
      have hdhat := sum_interior_hatBasisDeriv_eq_slope hmesh hu₀_xl hu₀_xr k hx
      simp only [sourceBubbleFun_def, modifiedHatBasisFun_def, hbub]
      have hsum_expand : (∑ i : Fin N, u₀ (mesh i.succ.castSucc) *
          (globalHatBasis mesh i.succ.castSucc x -
            (1 / 2 : ℝ) * (deriv β x / β x) * ((x - a) * (x - b)) *
              globalHatBasisDeriv mesh i.succ.castSucc x +
            (1 / 2 : ℝ) * (q x / β x) * ((x - a) * (x - b)) *
              globalHatBasis mesh i.succ.castSucc x)) =
          uI x - (1 / 2 : ℝ) * (deriv β x / β x) * ((x - a) * (x - b)) * uI' +
            (1 / 2 : ℝ) * (q x / β x) * ((x - a) * (x - b)) * uI x := by
        have h1 : ∀ i : Fin N, u₀ (mesh i.succ.castSucc) *
            (globalHatBasis mesh i.succ.castSucc x -
              (1 / 2 : ℝ) * (deriv β x / β x) * ((x - a) * (x - b)) *
                globalHatBasisDeriv mesh i.succ.castSucc x +
              (1 / 2 : ℝ) * (q x / β x) * ((x - a) * (x - b)) *
                globalHatBasis mesh i.succ.castSucc x) =
            u₀ (mesh i.succ.castSucc) * globalHatBasis mesh i.succ.castSucc x -
            ((1 / 2 : ℝ) * (deriv β x / β x) * ((x - a) * (x - b))) *
              (u₀ (mesh i.succ.castSucc) * globalHatBasisDeriv mesh i.succ.castSucc x) +
            ((1 / 2 : ℝ) * (q x / β x) * ((x - a) * (x - b))) *
              (u₀ (mesh i.succ.castSucc) * globalHatBasis mesh i.succ.castSucc x) :=
          fun i ↦ by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        dsimp only [uI, uI']; rw [hhat, hdhat]
      rw [hsum_expand, hx_ode]; dsimp only [uI, uI', a, b]; ring
    have hT1 : ∫ x in Ioo a b, (u₀ x - uI x - (1 / 2 : ℝ) * ((x - a) * (x - b)) * u₂ x) ^ 2 ≤
        (xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 4 * ∫ r in Ioo a b, (u₃ r) ^ 2 := by
      have hloc := endpointLinearInterp_bubble_l2_sq_le hk_lt
        ((continuous_h3Rep hlr u).continuousOn.mono hk_sub)
        ((continuous_h3Deriv1Rep hlr u).continuousOn.mono hk_sub)
        (fun s hs t ht ↦ h3Rep_sub_eq_intervalIntegral hlr u (hk_sub hs) (hk_sub ht))
        ((continuous_h3Deriv2Rep hlr u).continuousOn.mono hk_sub)
        (fun s hs t ht ↦ h3Deriv1Rep_sub_eq_intervalIntegral hlr u (hk_sub hs) (hk_sub ht))
        (hu₃_lp.mono_measure (Measure.restrict_mono hk_Ioo le_rfl))
        (fun s hs t ht ↦ h3Deriv2Rep_sub_eq_intervalIntegral hlr u (hk_sub hs) (hk_sub ht))
      have hba6 : (b - a) ^ 6 ≤ (xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 4 := by
        calc
          (b - a) ^ 6 = (b - a) ^ 2 * (b - a) ^ 4 := by ring
          _ ≤ (xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 4 :=
            mul_le_mul (pow_le_pow_left₀ (sub_nonneg.2 hk_lt.le)
                ((cell_sub_le_subdivisionMeshSize mesh k).trans hh_le) 2)
              (pow_le_pow_left₀ (sub_nonneg.2 hk_lt.le) (cell_sub_le_subdivisionMeshSize mesh k) 4)
              (pow_nonneg (sub_nonneg.2 hk_lt.le) 4) (sq_nonneg _)
      exact hloc.trans (mul_le_mul_of_nonneg_right hba6
        (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _))
    have hT1_int : IntegrableOn (fun x ↦
        (u₀ x - uI x - (1 / 2 : ℝ) * ((x - a) * (x - b)) * u₂ x) ^ 2) (Ioo a b) volume :=
      ((((continuous_h3Rep hlr u).continuousOn.sub
        (Real.continuous_endpointLinearInterp a b u₀).continuousOn).mono hk_sub).sub
        ((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).mul
          (continuousOn_id.sub continuousOn_const))).mul
          ((continuous_h3Deriv2Rep hlr u).continuousOn.mono hk_sub))).pow 2
        |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hβ_cont : ContinuousOn (fun x ↦ deriv β x / β x) (Ioo xl xr) :=
      (hβ_cd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).div hβ_cd.continuousOn
        fun x hx ↦ (hβ₀.trans_le (hβ_ge x hx)).ne'
    have hqβ_cont : ContinuousOn (fun x ↦ q x / β x) (Ioo xl xr) :=
      hq_cont.div hβ_cd.continuousOn fun x hx ↦ (hβ₀.trans_le (hβ_ge x hx)).ne'
    have hT2_int : IntegrableOn (fun x ↦
        ((-(1 / 2 : ℝ) * ((x - a) * (x - b)) * (deriv β x / β x)) * (u₁ x - uI')) ^ 2)
        (Ioo a b) volume := by
      have hc : MemLp (fun x ↦ -(1 / 2 : ℝ) * ((x - a) * (x - b)) * (deriv β x / β x)) ∞
          (volume.restrict (Ioo a b)) :=
        memLp_top_of_bound (((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).mul
          (continuousOn_id.sub continuousOn_const))).mul
          (hβ_cont.mono hk_Ioo)).aestronglyMeasurable
          measurableSet_Ioo) (subdivisionMeshSize mesh ^ 2 * Mβ)
          ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
            rw [Real.norm_eq_abs, abs_mul,
              show -(1 / 2 : ℝ) * ((x - a) * (x - b)) =
                -((1 / 2 : ℝ) * ((x - a) * (x - b))) by ring,
              abs_neg]
            exact mul_le_mul (abs_half_bubble_le hmesh.strictMono k hx) (hMβ x (hk_Ioo hx))
              (abs_nonneg _) (sq_nonneg _))
      exact (MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hc
        (memLp_two_of_integrableOn_sq
          (((continuous_h3Deriv1Rep hlr u).continuousOn.sub continuousOn_const).mono
            (hk_Ioo.trans Ioo_subset_Icc_self) |>.aestronglyMeasurable measurableSet_Ioo)
          hint_d)).integrable_sq
    have hT3_int : IntegrableOn (fun x ↦
        (((1 / 2 : ℝ) * ((x - a) * (x - b)) * (q x / β x)) * (u₀ x - uI x)) ^ 2)
        (Ioo a b) volume := by
      have hc : MemLp (fun x ↦ (1 / 2 : ℝ) * ((x - a) * (x - b)) * (q x / β x)) ∞
          (volume.restrict (Ioo a b)) :=
        memLp_top_of_bound (((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).mul
          (continuousOn_id.sub continuousOn_const))).mul
          (hqβ_cont.mono hk_Ioo)).aestronglyMeasurable
          measurableSet_Ioo) (subdivisionMeshSize mesh ^ 2 * Mq')
          ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (abs_half_bubble_le hmesh.strictMono k hx) (hMq' x (hk_Ioo hx))
              (abs_nonneg _) (sq_nonneg _))
      exact (MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hc
        (memLp_two_of_integrableOn_sq
          (((continuous_h3Rep hlr u).continuousOn.sub
            (Real.continuous_endpointLinearInterp a b u₀).continuousOn).mono
            (hk_Ioo.trans Ioo_subset_Icc_self) |>.aestronglyMeasurable measurableSet_Ioo)
          hint_v)).integrable_sq
    have h_int_a : IntegrableOn (fun x ↦
        (u₀ x - (sourceBubbleFun β f mesh x +
          ∑ i : Fin N, u₀ (mesh i.succ.castSucc) * modifiedHatBasisFun β q mesh i x)) ^ 2)
        (Ioo a b) volume := by
      have hint_all : IntegrableOn (fun x ↦
          ((Wkp.value 3 u - W1p.value (compactComparisonInterpH10 hlr hβ₀ hβ_ge hβ_cd hB
            hq_cont hQ F hmesh u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
            Lp ℝ 2 (volume.restrict (Ioo xl xr))) x) ^ 2) (Ioo xl xr) volume :=
        (Lp.memLp _).integrable_sq
      exact (hint_all.mono_set hk_Ioo).congr_fun_ae
        ((ae_restrict_of_ae_restrict_of_subset hk_Ioo hv_ae).mono fun x hx ↦ by
          dsimp only at hx ⊢; rw [hx])
    have hsum3 := integral_sq_le_three_of_ae h_int_a hT1_int hT2_int hT3_int hid_ae
    have hm2 := integral_mul_sq_le_of_ae_bound
      hint_d hT2_int ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
        rw [abs_mul,
          show -(1 / 2 : ℝ) * ((x - a) * (x - b)) = -((1 / 2 : ℝ) * ((x - a) * (x - b))) by ring,
          abs_neg]
        exact mul_le_mul (abs_half_bubble_le hmesh.strictMono k hx) (hMβ x (hk_Ioo hx))
          (abs_nonneg _) (sq_nonneg _))
    have hm3 := integral_mul_sq_le_of_ae_bound
      hint_v hT3_int ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
        rw [abs_mul]
        exact mul_le_mul (abs_half_bubble_le hmesh.strictMono k hx) (hMq' x (hk_Ioo hx))
          (abs_nonneg _) (sq_nonneg _))
    have hh6 : subdivisionMeshSize mesh ^ 6 ≤
        (xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 4 := by
      calc
        subdivisionMeshSize mesh ^ 6 =
            subdivisionMeshSize mesh ^ 2 * subdivisionMeshSize mesh ^ 4 := by ring
        _ ≤ (xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 4 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh_nn hh_le 2) (pow_nonneg hh_nn 4)
    have hb2 : (subdivisionMeshSize mesh ^ 2 * Mβ) ^ 2 * ∫ x in Ioo a b, (u₁ x - uI') ^ 2 ≤
        Mβ ^ 2 * (xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 4 * ∫ r in Ioo a b, (u₂ r) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hb_d (sq_nonneg (subdivisionMeshSize mesh ^ 2 * Mβ))
      refine h1.trans ?_
      calc
        (subdivisionMeshSize mesh ^ 2 * Mβ) ^ 2 *
            (subdivisionMeshSize mesh ^ 2 * ∫ r in Ioo (mesh k.castSucc) (mesh k.succ), u₂ r ^ 2)
            = Mβ ^ 2 * subdivisionMeshSize mesh ^ 6 *
                ∫ r in Ioo (mesh k.castSucc) (mesh k.succ), u₂ r ^ 2 := by ring
        _ ≤ Mβ ^ 2 * ((xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 4) *
                ∫ r in Ioo (mesh k.castSucc) (mesh k.succ), u₂ r ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh6 (sq_nonneg _))
              (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
        _ = Mβ ^ 2 * (xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 4 *
              ∫ r in Ioo a b, (u₂ r) ^ 2 := by
            dsimp only [a, b]; ring
    have hb3 : (subdivisionMeshSize mesh ^ 2 * Mq') ^ 2 * ∫ x in Ioo a b, (u₀ x - uI x) ^ 2 ≤
        Mq' ^ 2 * (xr - xl) ^ 4 * subdivisionMeshSize mesh ^ 4 * ∫ r in Ioo a b, (u₂ r) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hb_v (sq_nonneg (subdivisionMeshSize mesh ^ 2 * Mq'))
      refine h1.trans ?_
      calc
        (subdivisionMeshSize mesh ^ 2 * Mq') ^ 2 *
            ((xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 2 *
              ∫ r in Ioo (mesh k.castSucc) (mesh k.succ), u₂ r ^ 2)
            = Mq' ^ 2 * (xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 6 *
                ∫ r in Ioo (mesh k.castSucc) (mesh k.succ), u₂ r ^ 2 := by ring
        _ ≤ Mq' ^ 2 * (xr - xl) ^ 2 * ((xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 4) *
                ∫ r in Ioo (mesh k.castSucc) (mesh k.succ), u₂ r ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh6 (by positivity))
              (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
        _ = Mq' ^ 2 * (xr - xl) ^ 4 * subdivisionMeshSize mesh ^ 4 *
              ∫ r in Ioo a b, (u₂ r) ^ 2 := by
            dsimp only [a, b]; ring
    have hlin : 3 * (xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 4 *
          (∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (u₃ r) ^ 2) +
        3 * (Mβ ^ 2 * (xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 4 *
          ∫ r in Ioo a b, (u₂ r) ^ 2) +
        3 * (Mq' ^ 2 * (xr - xl) ^ 4 * subdivisionMeshSize mesh ^ 4 *
          ∫ r in Ioo a b, (u₂ r) ^ 2) =
        3 * (xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 4 *
          (∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (u₃ r) ^ 2) +
        3 * (Mβ ^ 2 * (xr - xl) ^ 2 + Mq' ^ 2 * (xr - xl) ^ 4) * subdivisionMeshSize mesh ^ 4 *
          (∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (u₂ r) ^ 2) := by
      dsimp only [a, b]; ring
    linarith [hsum3, hT1, hm2, hm3, hb2, hb3, hlin]
  have hsq_tot : ‖Wkp.value 3 u - W1p.value (compactComparisonInterpH10 hlr hβ₀ hβ_ge hβ_cd hB
      hq_cont hQ F hmesh u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)‖ ^ 2 ≤
      (C_val * subdivisionMeshSize mesh ^ 2) ^ 2 := by
    rw [norm_lp_two_sq_eq_sum_cell_integral hmesh hv_ae]
    have hsum_le : (∑ k : Fin (N + 1), ∫ x in Ioo (mesh k.castSucc) (mesh k.succ),
        (u₀ x - (sourceBubbleFun β f mesh x +
          ∑ i : Fin N, u₀ (mesh i.succ.castSucc) * modifiedHatBasisFun β q mesh i x)) ^ 2) ≤
        3 * (xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 4 * ‖u‖ ^ 2 +
        3 * (Mβ ^ 2 * (xr - xl) ^ 2 + Mq' ^ 2 * (xr - xl) ^ 4) * subdivisionMeshSize mesh ^ 4 *
          ‖u‖ ^ 2 := by
      calc
        (∑ k : Fin (N + 1), ∫ x in Ioo (mesh k.castSucc) (mesh k.succ),
            (u₀ x - (sourceBubbleFun β f mesh x +
              ∑ i : Fin N, u₀ (mesh i.succ.castSucc) * modifiedHatBasisFun β q mesh i x)) ^ 2)
            ≤ ∑ k : Fin (N + 1), (3 * (xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 4 *
                (∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (u₃ r) ^ 2) +
              3 * (Mβ ^ 2 * (xr - xl) ^ 2 + Mq' ^ 2 * (xr - xl) ^ 4) *
                subdivisionMeshSize mesh ^ 4 *
                (∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (u₂ r) ^ 2)) :=
          Finset.sum_le_sum fun k _ ↦ hcell k
        _ = 3 * (xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 4 *
              (∑ k : Fin (N + 1), ∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (u₃ r) ^ 2) +
            3 * (Mβ ^ 2 * (xr - xl) ^ 2 + Mq' ^ 2 * (xr - xl) ^ 4) *
              subdivisionMeshSize mesh ^ 4 *
              (∑ k : Fin (N + 1), ∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (u₂ r) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 3 * (xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 4 * ‖u‖ ^ 2 +
              3 * (Mβ ^ 2 * (xr - xl) ^ 2 + Mq' ^ 2 * (xr - xl) ^ 4) *
                subdivisionMeshSize mesh ^ 4 * ‖u‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hu3_sum (by positivity))
            (mul_le_mul_of_nonneg_left hu2_sum (by positivity))
    refine hsum_le.trans ?_
    have hcoeff : 3 * ((xr - xl) ^ 2 * ‖u‖ ^ 2 + Mβ ^ 2 * (xr - xl) ^ 2 * ‖u‖ ^ 2 +
        Mq' ^ 2 * (xr - xl) ^ 4 * ‖u‖ ^ 2) ≤ C_val ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; linarith
    calc
      3 * (xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 4 * ‖u‖ ^ 2 +
          3 * (Mβ ^ 2 * (xr - xl) ^ 2 + Mq' ^ 2 * (xr - xl) ^ 4) *
            subdivisionMeshSize mesh ^ 4 * ‖u‖ ^ 2 =
          (3 * ((xr - xl) ^ 2 * ‖u‖ ^ 2 + Mβ ^ 2 * (xr - xl) ^ 2 * ‖u‖ ^ 2 +
            Mq' ^ 2 * (xr - xl) ^ 4 * ‖u‖ ^ 2)) * subdivisionMeshSize mesh ^ 4 := by ring
      _ ≤ C_val ^ 2 * subdivisionMeshSize mesh ^ 4 :=
        mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hh_nn 4)
      _ = (C_val * subdivisionMeshSize mesh ^ 2) ^ 2 := by ring
  rwa [← sq_le_sq₀ (norm_nonneg _) (by positivity)]

private lemma gradient_cell_l2_sq_le {xl xr β₀ Mβ Mq' Mu0 Mu1 : ℝ} {β q f : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr)) (hq_cont : ContinuousOn q (Ioo xl xr))
    (hMβ : ∀ x ∈ Ioo xl xr, |deriv β x / β x| ≤ Mβ)
    (hMq'0 : 0 ≤ Mq') (hMq' : ∀ x ∈ Ioo xl xr, |q x / β x| ≤ Mq')
    (hMu1_nn : 0 ≤ Mu1)
    {u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3}
    (hMu0 : ∀ x ∈ Icc xl xr, ‖h3Rep hlr u x‖ ≤ Mu0)
    (hMu1 : ∀ x ∈ Icc xl xr, ‖h3Deriv1Rep hlr u x‖ ≤ Mu1)
    {Rβ₀ Rq₀ Rf₀ : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    {H_lp : Lp ℝ 2 (volume.restrict (Ioo xl xr))}
    (hH_ae : ∀ᵐ x ∂volume.restrict (Ioo xl xr),
      |W1p.gradient (wkpThreeSecondDerivW1p xl xr u) x| + |W1p.gradient Rf₀ x| +
        Mu1 * |W1p.gradient Rβ₀ x| + Mu0 * |W1p.gradient Rq₀ x| + Mu1 * Mq' = H_lp x)
    {N : ℕ} {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (hode : ∀ᵐ x ∂volume.restrict (Ioo xl xr),
      h3Deriv2Rep hlr u x =
        -(deriv β x / β x) * h3Deriv1Rep hlr u x + q x / β x * h3Rep hlr u x - f x / β x)
    (hu₀_xl : h3Rep hlr u xl = 0) (hu₀_xr : h3Rep hlr u xr = 0)
    (hu₂_lp : MemLp (h3Deriv2Rep hlr u) 2 (volume.restrict (Ioo xl xr)))
    (k : Fin (N + 1))
    (h_int_a : IntegrableOn (fun x ↦
      (h3Deriv1Rep hlr u x - (-(1 / 2 : ℝ) * W1p.gradient Rf₀ x * subdivisionCellBubble mesh x -
        (1 / 2 : ℝ) * (f x / β x) * subdivisionCellBubbleDeriv mesh x +
        ∑ i : Fin N, h3Rep hlr u (mesh i.succ.castSucc) *
          (globalHatBasisDeriv mesh i.succ.castSucc x -
          (1 / 2 : ℝ) * W1p.gradient Rβ₀ x * subdivisionCellBubble mesh x *
            globalHatBasisDeriv mesh i.succ.castSucc x -
          (1 / 2 : ℝ) * (deriv β x / β x) * subdivisionCellBubbleDeriv mesh x *
            globalHatBasisDeriv mesh i.succ.castSucc x +
          (1 / 2 : ℝ) * W1p.gradient Rq₀ x * subdivisionCellBubble mesh x *
            globalHatBasis mesh i.succ.castSucc x +
          (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubbleDeriv mesh x *
            globalHatBasis mesh i.succ.castSucc x +
          (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubble mesh x *
            globalHatBasisDeriv mesh i.succ.castSucc x))) ^ 2)
      (Ioo (mesh k.castSucc) (mesh k.succ)) volume) :
    (∫ x in Ioo (mesh k.castSucc) (mesh k.succ),
      (h3Deriv1Rep hlr u x - (-(1 / 2 : ℝ) * W1p.gradient Rf₀ x * subdivisionCellBubble mesh x -
        (1 / 2 : ℝ) * (f x / β x) * subdivisionCellBubbleDeriv mesh x +
        ∑ i : Fin N, h3Rep hlr u (mesh i.succ.castSucc) *
          (globalHatBasisDeriv mesh i.succ.castSucc x -
          (1 / 2 : ℝ) * W1p.gradient Rβ₀ x * subdivisionCellBubble mesh x *
            globalHatBasisDeriv mesh i.succ.castSucc x -
          (1 / 2 : ℝ) * (deriv β x / β x) * subdivisionCellBubbleDeriv mesh x *
            globalHatBasisDeriv mesh i.succ.castSucc x +
          (1 / 2 : ℝ) * W1p.gradient Rq₀ x * subdivisionCellBubble mesh x *
            globalHatBasis mesh i.succ.castSucc x +
          (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubbleDeriv mesh x *
            globalHatBasis mesh i.succ.castSucc x +
          (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubble mesh x *
            globalHatBasisDeriv mesh i.succ.castSucc x))) ^ 2) ≤
    4 * (2 * subdivisionMeshSize mesh ^ 4 *
      (∫ r in Ioo (mesh k.castSucc) (mesh k.succ),
        (W1p.gradient (wkpThreeSecondDerivW1p xl xr u) r) ^ 2)) +
    4 * (Mβ ^ 2 * subdivisionMeshSize mesh ^ 4 *
      (∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (h3Deriv2Rep hlr u r) ^ 2)) +
    4 * (Mq' ^ 2 * (xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 4 *
      (∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (h3Deriv2Rep hlr u r) ^ 2)) +
    4 * (subdivisionMeshSize mesh ^ 4 *
      (∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (H_lp r) ^ 2)) := by
  set u₀ : ℝ → ℝ := h3Rep hlr u
  set u₁ : ℝ → ℝ := h3Deriv1Rep hlr u
  set u₂ : ℝ → ℝ := h3Deriv2Rep hlr u
  set u₃ : ℝ → ℝ := fun x ↦ W1p.gradient (wkpThreeSecondDerivW1p xl xr u) x
  have hu₃_lp : MemLp u₃ 2 (volume.restrict (Ioo xl xr)) :=
    Lp.memLp (W1p.gradient (wkpThreeSecondDerivW1p xl xr u))
  have hh_nn := subdivisionMeshSize_nonneg hmesh.strictMono.monotone
  set a := mesh k.castSucc
  set b := mesh k.succ
  obtain ⟨hk_lt, hk_sub, hk_Ioo⟩ := cell_interval_bounds hmesh k
  set uI := Real.endpointLinearInterp a b u₀
  set uI' := (u₀ b - u₀ a) / (b - a)
  have huI_le : ∀ x ∈ Icc a b, |uI x| ≤ Mu0 := fun x hx ↦
    abs_endpointLinearInterp_le_of_bound hk_lt.le
      (by simpa [Real.norm_eq_abs] using hMu0 a (hk_sub (left_mem_Icc.2 hk_lt.le)))
      (by simpa [Real.norm_eq_abs] using hMu0 b (hk_sub (right_mem_Icc.2 hk_lt.le))) hx
  have huI'_le : |uI'| ≤ Mu1 :=
    abs_slope_le_of_ftc hk_lt ((continuous_h3Deriv1Rep hlr u).continuousOn.mono hk_sub)
      (fun s hs t ht ↦ h3Rep_sub_eq_intervalIntegral hlr u (hk_sub hs) (hk_sub ht))
      (fun r hr ↦ by simpa [Real.norm_eq_abs] using hMu1 r (hk_sub hr))
  obtain ⟨hint_d, hint_v, hb_d, hb_v⟩ := cell_h2_interp_bounds hmesh
    (continuous_h3Rep hlr u).continuousOn (continuous_h3Deriv1Rep hlr u).continuousOn
    hu₂_lp (fun s hs t ht ↦ h3Rep_sub_eq_intervalIntegral hlr u hs ht)
    (fun s hs t ht ↦ h3Deriv1Rep_sub_eq_intervalIntegral hlr u hs ht) k
  let G1 : ℝ → ℝ := fun x ↦ u₁ x - uI' - (1 / 2 : ℝ) * (2 * x - a - b) * u₂ x -
    (1 / 2 : ℝ) * ((x - a) * (x - b)) * u₃ x
  let G2 : ℝ → ℝ := fun x ↦
    (-(1 / 2 : ℝ) * (2 * x - a - b) * (deriv β x / β x)) * (u₁ x - uI')
  let G3 : ℝ → ℝ := fun x ↦
    ((1 / 2 : ℝ) * (2 * x - a - b) * (q x / β x)) * (u₀ x - uI x)
  let B4 : ℝ → ℝ := fun x ↦ u₃ x + W1p.gradient Rf₀ x + W1p.gradient Rβ₀ x * uI' -
    W1p.gradient Rq₀ x * uI x - (q x / β x) * uI'
  let G4 : ℝ → ℝ := fun x ↦ ((1 / 2 : ℝ) * ((x - a) * (x - b))) * B4 x
  have hid_ae : (fun x ↦ u₁ x - (-(1 / 2 : ℝ) * W1p.gradient Rf₀ x * subdivisionCellBubble mesh x -
      (1 / 2 : ℝ) * (f x / β x) * subdivisionCellBubbleDeriv mesh x +
      ∑ i : Fin N, u₀ (mesh i.succ.castSucc) * (
        globalHatBasisDeriv mesh i.succ.castSucc x -
        (1 / 2 : ℝ) * W1p.gradient Rβ₀ x * subdivisionCellBubble mesh x *
          globalHatBasisDeriv mesh i.succ.castSucc x -
        (1 / 2 : ℝ) * (deriv β x / β x) * subdivisionCellBubbleDeriv mesh x *
          globalHatBasisDeriv mesh i.succ.castSucc x +
        (1 / 2 : ℝ) * W1p.gradient Rq₀ x * subdivisionCellBubble mesh x *
          globalHatBasis mesh i.succ.castSucc x +
        (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubbleDeriv mesh x *
          globalHatBasis mesh i.succ.castSucc x +
        (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubble mesh x *
          globalHatBasisDeriv mesh i.succ.castSucc x))) =ᵐ[
      volume.restrict (Ioo a b)] fun x ↦ G1 x + G2 x + G3 x + G4 x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset hk_Ioo hode] with x hx hx_ode
    have hxIcc := Ioo_subset_Icc_self hx
    have hbub := subdivisionCellBubble_eq_on_cell hmesh.strictMono k hxIcc
    have hdbub := subdivisionCellBubbleDeriv_eq_of_mem_Ioo hmesh.strictMono k hx
    have hhat := sum_interior_hatBasis_eq_endpointLinearInterp hmesh hu₀_xl hu₀_xr k hxIcc
    have hdhat := sum_interior_hatBasisDeriv_eq_slope hmesh hu₀_xl hu₀_xr k hx
    rw [hbub, hdbub]
    have hsum_expand : (∑ i : Fin N, u₀ (mesh i.succ.castSucc) * (
        globalHatBasisDeriv mesh i.succ.castSucc x -
        (1 / 2 : ℝ) * W1p.gradient Rβ₀ x * ((x - a) * (x - b)) *
          globalHatBasisDeriv mesh i.succ.castSucc x -
        (1 / 2 : ℝ) * (deriv β x / β x) * (2 * x - a - b) *
          globalHatBasisDeriv mesh i.succ.castSucc x +
        (1 / 2 : ℝ) * W1p.gradient Rq₀ x * ((x - a) * (x - b)) *
          globalHatBasis mesh i.succ.castSucc x +
        (1 / 2 : ℝ) * (q x / β x) * (2 * x - a - b) *
          globalHatBasis mesh i.succ.castSucc x +
        (1 / 2 : ℝ) * (q x / β x) * ((x - a) * (x - b)) *
          globalHatBasisDeriv mesh i.succ.castSucc x)) =
        uI' - (1 / 2 : ℝ) * W1p.gradient Rβ₀ x * ((x - a) * (x - b)) * uI' -
        (1 / 2 : ℝ) * (deriv β x / β x) * (2 * x - a - b) * uI' +
        (1 / 2 : ℝ) * W1p.gradient Rq₀ x * ((x - a) * (x - b)) * uI x +
        (1 / 2 : ℝ) * (q x / β x) * (2 * x - a - b) * uI x +
        (1 / 2 : ℝ) * (q x / β x) * ((x - a) * (x - b)) * uI' := by
      have h1 : ∀ i : Fin N, u₀ (mesh i.succ.castSucc) *
          (globalHatBasisDeriv mesh i.succ.castSucc x -
          (1 / 2 : ℝ) * W1p.gradient Rβ₀ x * ((x - a) * (x - b)) *
            globalHatBasisDeriv mesh i.succ.castSucc x -
          (1 / 2 : ℝ) * (deriv β x / β x) * (2 * x - a - b) *
            globalHatBasisDeriv mesh i.succ.castSucc x +
          (1 / 2 : ℝ) * W1p.gradient Rq₀ x * ((x - a) * (x - b)) *
            globalHatBasis mesh i.succ.castSucc x +
          (1 / 2 : ℝ) * (q x / β x) * (2 * x - a - b) *
            globalHatBasis mesh i.succ.castSucc x +
          (1 / 2 : ℝ) * (q x / β x) * ((x - a) * (x - b)) *
            globalHatBasisDeriv mesh i.succ.castSucc x) =
          u₀ (mesh i.succ.castSucc) * globalHatBasisDeriv mesh i.succ.castSucc x -
          ((1 / 2 : ℝ) * W1p.gradient Rβ₀ x * ((x - a) * (x - b))) *
            (u₀ (mesh i.succ.castSucc) * globalHatBasisDeriv mesh i.succ.castSucc x) -
          ((1 / 2 : ℝ) * (deriv β x / β x) * (2 * x - a - b)) *
            (u₀ (mesh i.succ.castSucc) * globalHatBasisDeriv mesh i.succ.castSucc x) +
          ((1 / 2 : ℝ) * W1p.gradient Rq₀ x * ((x - a) * (x - b))) *
            (u₀ (mesh i.succ.castSucc) * globalHatBasis mesh i.succ.castSucc x) +
          ((1 / 2 : ℝ) * (q x / β x) * (2 * x - a - b)) *
            (u₀ (mesh i.succ.castSucc) * globalHatBasis mesh i.succ.castSucc x) +
          ((1 / 2 : ℝ) * (q x / β x) * ((x - a) * (x - b))) *
            (u₀ (mesh i.succ.castSucc) * globalHatBasisDeriv mesh i.succ.castSucc x) :=
        fun i ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      dsimp only [uI, uI']; rw [hhat, hdhat]
    rw [hsum_expand]
    dsimp only [G1, G2, G3, G4, B4, uI, uI', a, b]
    rw [hx_ode]; ring
  have hG1 : ∫ x in Ioo a b, (G1 x) ^ 2 ≤
      2 * subdivisionMeshSize mesh ^ 4 * ∫ r in Ioo a b, (u₃ r) ^ 2 := by
    have hloc := endpointLinearInterp_bubble_deriv_l2_sq_le hk_lt
      ((continuous_h3Deriv1Rep hlr u).continuousOn.mono hk_sub)
      (fun s hs t ht ↦ h3Rep_sub_eq_intervalIntegral hlr u (hk_sub hs) (hk_sub ht))
      ((continuous_h3Deriv2Rep hlr u).continuousOn.mono hk_sub)
      (fun s hs t ht ↦ h3Deriv1Rep_sub_eq_intervalIntegral hlr u (hk_sub hs) (hk_sub ht))
      (hu₃_lp.mono_measure (Measure.restrict_mono hk_Ioo le_rfl))
      (fun s hs t ht ↦ h3Deriv2Rep_sub_eq_intervalIntegral hlr u (hk_sub hs) (hk_sub ht))
    exact hloc.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_nonneg.2 hk_lt.le) (cell_sub_le_subdivisionMeshSize mesh k) 4)
        zero_le_two)
      (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)).trans_eq (by ring))
  have hβ_cont : ContinuousOn (fun x ↦ deriv β x / β x) (Ioo xl xr) :=
    (hβ_cd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).div hβ_cd.continuousOn
      fun x hx ↦ (hβ₀.trans_le (hβ_ge x hx)).ne'
  have hqβ_cont : ContinuousOn (fun x ↦ q x / β x) (Ioo xl xr) :=
    hq_cont.div hβ_cd.continuousOn fun x hx ↦ (hβ₀.trans_le (hβ_ge x hx)).ne'
  have hG1_int : IntegrableOn (fun x ↦ (G1 x) ^ 2) (Ioo a b) volume := by
    have hcont_m1 : ContinuousOn
        (fun x ↦ u₁ x - uI' - (1 / 2 : ℝ) * (2 * x - a - b) * u₂ x) (Icc a b) :=
      (((continuous_h3Deriv1Rep hlr u).continuousOn.sub continuousOn_const).sub
        ((continuousOn_const.mul (((continuousOn_const.mul continuousOn_id).sub
          continuousOn_const).sub continuousOn_const)).mul
          (continuous_h3Deriv2Rep hlr u).continuousOn)).mono hk_sub
    have hm1 : MemLp (fun x ↦ u₁ x - uI' - (1 / 2 : ℝ) * (2 * x - a - b) * u₂ x) 2
        (volume.restrict (Ioo a b)) :=
      memLp_two_of_integrableOn_sq
        ((hcont_m1.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
        ((hcont_m1.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    have hc2 : MemLp (fun x ↦ (1 / 2 : ℝ) * ((x - a) * (x - b))) ∞
        (volume.restrict (Ioo a b)) :=
      memLp_top_of_bound ((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).mul
        (continuousOn_id.sub continuousOn_const))).aestronglyMeasurable measurableSet_Ioo)
        (subdivisionMeshSize mesh ^ 2)
        ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
          rw [Real.norm_eq_abs]; exact abs_half_bubble_le hmesh.strictMono k hx)
    exact (hm1.sub (MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hc2
      (hu₃_lp.mono_measure (Measure.restrict_mono hk_Ioo le_rfl)))).integrable_sq
  have hG2_int : IntegrableOn (fun x ↦ (G2 x) ^ 2) (Ioo a b) volume := by
    have hc : MemLp (fun x ↦ -(1 / 2 : ℝ) * (2 * x - a - b) * (deriv β x / β x)) ∞
        (volume.restrict (Ioo a b)) :=
      memLp_top_of_bound (((continuousOn_const.mul (((continuousOn_const.mul
        continuousOn_id).sub continuousOn_const).sub continuousOn_const)).mul
        (hβ_cont.mono hk_Ioo)).aestronglyMeasurable measurableSet_Ioo)
        (subdivisionMeshSize mesh * Mβ)
        ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_mul,
            show -(1 / 2 : ℝ) * (2 * x - a - b) = -((1 / 2 : ℝ) * (2 * x - a - b)) by ring,
            abs_neg]
          exact mul_le_mul (abs_half_bubbleDeriv_le hmesh.strictMono k hx) (hMβ x (hk_Ioo hx))
            (abs_nonneg _) hh_nn)
    exact (MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hc
      (memLp_two_of_integrableOn_sq
        (((continuous_h3Deriv1Rep hlr u).continuousOn.sub continuousOn_const).mono
          (hk_Ioo.trans Ioo_subset_Icc_self) |>.aestronglyMeasurable measurableSet_Ioo)
        hint_d)).integrable_sq
  have hG3_int : IntegrableOn (fun x ↦ (G3 x) ^ 2) (Ioo a b) volume := by
    have hc : MemLp (fun x ↦ (1 / 2 : ℝ) * (2 * x - a - b) * (q x / β x)) ∞
        (volume.restrict (Ioo a b)) :=
      memLp_top_of_bound (((continuousOn_const.mul (((continuousOn_const.mul
        continuousOn_id).sub continuousOn_const).sub continuousOn_const)).mul
        (hqβ_cont.mono hk_Ioo)).aestronglyMeasurable measurableSet_Ioo)
        (subdivisionMeshSize mesh * Mq')
        ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (abs_half_bubbleDeriv_le hmesh.strictMono k hx) (hMq' x (hk_Ioo hx))
            (abs_nonneg _) hh_nn)
    exact (MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hc
      (memLp_two_of_integrableOn_sq
        (((continuous_h3Rep hlr u).continuousOn.sub
          (Real.continuous_endpointLinearInterp a b u₀).continuousOn).mono
          (hk_Ioo.trans Ioo_subset_Icc_self) |>.aestronglyMeasurable measurableSet_Ioo)
        hint_v)).integrable_sq
  have hB4_lp : MemLp B4 2 (volume.restrict (Ioo a b)) := by
    have h1 : MemLp u₃ 2 (volume.restrict (Ioo a b)) :=
      hu₃_lp.mono_measure (Measure.restrict_mono hk_Ioo le_rfl)
    have h2 : MemLp (W1p.gradient Rf₀) 2 (volume.restrict (Ioo a b)) :=
      (Lp.memLp (W1p.gradient Rf₀)).mono_measure (Measure.restrict_mono hk_Ioo le_rfl)
    have h3 : MemLp (fun x ↦ W1p.gradient Rβ₀ x * uI') 2 (volume.restrict (Ioo a b)) :=
      ((Lp.memLp (W1p.gradient Rβ₀)).mono_measure
        (Measure.restrict_mono hk_Ioo le_rfl)).mul_const uI'
    have h4 : MemLp (fun x ↦ W1p.gradient Rq₀ x * uI x) 2 (volume.restrict (Ioo a b)) := by
      have huI_top : MemLp uI ∞ (volume.restrict (Ioo a b)) :=
        memLp_top_of_bound (((Real.continuous_endpointLinearInterp a b u₀).continuousOn.mono
          Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) Mu0
          ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
            rw [Real.norm_eq_abs]; exact huI_le x (Ioo_subset_Icc_self hx))
      simpa only [mul_comm] using MemLp.fun_mul (p := ∞) (q := 2) (r := 2) huI_top
        ((Lp.memLp (W1p.gradient Rq₀)).mono_measure (Measure.restrict_mono hk_Ioo le_rfl))
    have h5 : MemLp (fun x ↦ (q x / β x) * uI') 2 (volume.restrict (Ioo a b)) :=
      memLp_two_of_integrableOn_sq
        (((hqβ_cont.mono hk_Ioo).mul continuousOn_const).aestronglyMeasurable measurableSet_Ioo)
        (Integrable.mono' (g := fun _ ↦ (Mq' * Mu1) ^ 2)
          (integrableOn_const (C := (Mq' * Mu1) ^ 2)
            (hs := measure_Ioo_lt_top.ne) (hC := by finiteness))
          ((((hqβ_cont.mono hk_Ioo).mul continuousOn_const).pow 2).aestronglyMeasurable
            measurableSet_Ioo)
          ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
            rw [Real.norm_eq_abs, abs_pow]
            have hbd : |(q x / β x) * uI'| ≤ Mq' * Mu1 := by
              rw [abs_mul]; exact mul_le_mul (hMq' x (hk_Ioo hx)) huI'_le (abs_nonneg _) hMq'0
            exact pow_le_pow_left₀ (abs_nonneg _) hbd 2))
    exact (((h1.add h2).add h3).sub h4).sub h5
  have hG4_int : IntegrableOn (fun x ↦ (G4 x) ^ 2) (Ioo a b) volume := by
    have hc : MemLp (fun x ↦ (1 / 2 : ℝ) * ((x - a) * (x - b))) ∞
        (volume.restrict (Ioo a b)) :=
      memLp_top_of_bound ((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).mul
        (continuousOn_id.sub continuousOn_const))).aestronglyMeasurable measurableSet_Ioo)
        (subdivisionMeshSize mesh ^ 2)
        ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
          rw [Real.norm_eq_abs]; exact abs_half_bubble_le hmesh.strictMono k hx)
    exact (MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hc hB4_lp).integrable_sq
  have hsum4 := integral_sq_le_four_of_ae h_int_a hG1_int hG2_int hG3_int hG4_int hid_ae
  have hm2 := integral_mul_sq_le_of_ae_bound
    hint_d hG2_int ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
      rw [abs_mul,
        show -(1 / 2 : ℝ) * (2 * x - a - b) = -((1 / 2 : ℝ) * (2 * x - a - b)) by ring,
        abs_neg]
      exact mul_le_mul (abs_half_bubbleDeriv_le hmesh.strictMono k hx) (hMβ x (hk_Ioo hx))
        (abs_nonneg _) hh_nn)
  have hm3 := integral_mul_sq_le_of_ae_bound
    hint_v hG3_int ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
      rw [abs_mul]
      exact mul_le_mul (abs_half_bubbleDeriv_le hmesh.strictMono k hx) (hMq' x (hk_Ioo hx))
        (abs_nonneg _) hh_nn)
  have hB4_le_H : ∫ x in Ioo a b, (B4 x) ^ 2 ≤ ∫ x in Ioo a b, (H_lp x) ^ 2 := by
    refine integral_mono_ae hB4_lp.integrable_sq
      (IntegrableOn.mono_set (Lp.memLp H_lp).integrable_sq hk_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset hk_Ioo hH_ae] with x hx hHx
    have hB4_abs : |B4 x| ≤ H_lp x := by
      rw [← hHx]
      dsimp only [B4]
      have h1 : |u₃ x + W1p.gradient Rf₀ x + W1p.gradient Rβ₀ x * uI' -
          W1p.gradient Rq₀ x * uI x - (q x / β x) * uI'| ≤
          |u₃ x| + |W1p.gradient Rf₀ x| + |W1p.gradient Rβ₀ x * uI'| +
            |W1p.gradient Rq₀ x * uI x| + |(q x / β x) * uI'| := by
        have t1 := abs_sub (u₃ x + W1p.gradient Rf₀ x + W1p.gradient Rβ₀ x * uI' -
          W1p.gradient Rq₀ x * uI x) ((q x / β x) * uI')
        have t2 := abs_sub (u₃ x + W1p.gradient Rf₀ x + W1p.gradient Rβ₀ x * uI')
          (W1p.gradient Rq₀ x * uI x)
        have t3 := abs_add_le (u₃ x + W1p.gradient Rf₀ x) (W1p.gradient Rβ₀ x * uI')
        have t4 := abs_add_le (u₃ x) (W1p.gradient Rf₀ x)
        linarith
      have h2 : |W1p.gradient Rβ₀ x * uI'| ≤ Mu1 * |W1p.gradient Rβ₀ x| := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right huI'_le (abs_nonneg _)
      have h3 : |W1p.gradient Rq₀ x * uI x| ≤ Mu0 * |W1p.gradient Rq₀ x| := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (huI_le x (Ioo_subset_Icc_self hx)) (abs_nonneg _)
      have h4 : |(q x / β x) * uI'| ≤ Mu1 * Mq' := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul huI'_le (hMq' x (hk_Ioo hx)) (abs_nonneg _) hMu1_nn
      linarith
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hB4_abs 2
  have hm4 : ∫ x in Ioo a b, (G4 x) ^ 2 ≤
      subdivisionMeshSize mesh ^ 4 * ∫ r in Ioo a b, (H_lp r) ^ 2 := by
    have hm := integral_mul_sq_le_of_ae_bound hB4_lp.integrable_sq hG4_int
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
        abs_half_bubble_le hmesh.strictMono k hx)
    exact (hm.trans (mul_le_mul_of_nonneg_left hB4_le_H (sq_nonneg _))).trans_eq (by ring)
  have hb2 : (subdivisionMeshSize mesh * Mβ) ^ 2 * ∫ x in Ioo a b, (u₁ x - uI') ^ 2 ≤
      Mβ ^ 2 * subdivisionMeshSize mesh ^ 4 * ∫ r in Ioo a b, (u₂ r) ^ 2 :=
    (mul_le_mul_of_nonneg_left hb_d (sq_nonneg _)).trans_eq (by dsimp only [a, b]; ring)
  have hb3 : (subdivisionMeshSize mesh * Mq') ^ 2 * ∫ x in Ioo a b, (u₀ x - uI x) ^ 2 ≤
      Mq' ^ 2 * (xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 4 * ∫ r in Ioo a b, (u₂ r) ^ 2 :=
    (mul_le_mul_of_nonneg_left hb_v (sq_nonneg _)).trans_eq (by dsimp only [a, b]; ring)
  linarith [hsum4, hG1, hm2, hm3, hb2, hb3, hm4]

private lemma norm_gradient_sub_compactComparisonInterpH10_le {xl xr β₀ : ℝ}
    {β q f : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    (hF : W1p.value F =ᵐ[volume.restrict (Ioo xl xr)] f)
    (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3)
    (hu : IsSturmLiouvilleWeakSol xl xr β q f (Wkp.firstOrder 2 u)) :
    ∃ C_grad > 0, ∀ {N : ℕ} {mesh : Fin (N + 2) → ℝ}
      (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr),
      ‖W1p.gradient (Wkp.firstOrder 2 u) - W1p.gradient (compactComparisonInterpH10 hlr hβ₀ hβ_ge
        hβ_cd hB hq_cont hQ F hmesh u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)‖ ≤
        C_grad * subdivisionMeshSize mesh ^ 2 := by
  obtain ⟨hRβ₀_ex, _, Mβ, _, hMβ⟩ := exists_w1p_and_memLp_top_deriv_div_self hlr hβ₀ hβ_cd hB hβ_ge
  obtain ⟨Mq, hMq0, hMq⟩ := exists_abs_le_of_continuousOn_of_exists_w1p hlr hq_cont hQ
  set Mq' : ℝ := Mq / β₀
  have hMq'0 : 0 ≤ Mq' := div_nonneg hMq0 hβ₀.le
  have hMq' : ∀ x ∈ Ioo xl xr, |q x / β x| ≤ Mq' := fun x hx ↦ by
    rw [abs_div, abs_of_pos (hβ₀.trans_le (hβ_ge x hx))]
    exact div_le_div₀ hMq0 (hMq x hx) hβ₀ (hβ_ge x hx)
  let Rβ₀ := hRβ₀_ex.choose
  have hRβ₀ := hRβ₀_ex.choose_spec
  have hRq₀_ex := exists_w1p_div_of_contDiffOn_of_exists_wkp_two hlr hβ₀ hB hβ_ge hQ
  let Rq₀ := hRq₀_ex.choose
  have hRq₀ := hRq₀_ex.choose_spec
  have hRf₀_ex := exists_w1p_div_of_contDiffOn_of_exists_wkp_two hlr hβ₀ hB hβ_ge
    ⟨F, W1p.value_ae_eq_intervalRepresentativeL hlr F⟩
  let Rf₀ := hRf₀_ex.choose
  have hRf₀ := hRf₀_ex.choose_spec
  obtain ⟨Mu0, hMu0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_h3Rep hlr u).continuousOn
  obtain ⟨Mu1, hMu1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_h3Deriv1Rep hlr u).continuousOn
  have hMu1_nn : 0 ≤ Mu1 := (norm_nonneg _).trans (hMu1 xl (left_mem_Icc.2 hlr.le))
  set u₀ : ℝ → ℝ := h3Rep hlr u
  set u₁ : ℝ → ℝ := h3Deriv1Rep hlr u
  set u₂ : ℝ → ℝ := h3Deriv2Rep hlr u
  set u₃ : ℝ → ℝ := fun x ↦ W1p.gradient (wkpThreeSecondDerivW1p xl xr u) x
  let H_lp : Lp ℝ 2 (volume.restrict (Ioo xl xr)) :=
    (Lp.memLp (W1p.gradient (wkpThreeSecondDerivW1p xl xr u))).norm.toLp _ +
    (Lp.memLp (W1p.gradient Rf₀)).norm.toLp _ +
    Mu1 • (Lp.memLp (W1p.gradient Rβ₀)).norm.toLp _ +
    Mu0 • (Lp.memLp (W1p.gradient Rq₀)).norm.toLp _ +
    (memLp_const (Mu1 * Mq') : MemLp (fun _ : ℝ ↦ Mu1 * Mq') 2
      (volume.restrict (Ioo xl xr))).toLp _
  set C_grad : ℝ := Real.sqrt (4 * (2 * ‖u‖ ^ 2 + Mβ ^ 2 * ‖u‖ ^ 2 +
    Mq' ^ 2 * (xr - xl) ^ 2 * ‖u‖ ^ 2 + ‖H_lp‖ ^ 2) + 1)
  refine ⟨C_grad, by positivity, fun {N} {mesh} hmesh ↦ ?_⟩
  have hβ_inf := memLp_top_of_contDiffOn_of_exists_wkp_two hlr hβ_cd hB
  have hq_inf := memLp_top_of_continuousOn_of_exists_w1p hlr hq_cont hQ
  have hf_lp : MemLp f 2 (volume.restrict (Ioo xl xr)) := (Lp.memLp (W1p.value F)).ae_eq hF
  have hode := h3Deriv2Rep_ae_eq_of_isSturmLiouvilleWeakSol hlr hβ₀ hβ_ge hβ_cd hβ_inf hq_inf
    hf_lp hu
  have hu₀_xl : u₀ xl = 0 := h3Rep_left_eq_zero hlr (isSturmLiouvilleWeakSol_iff.1 hu).1
  have hu₀_xr : u₀ xr = 0 := h3Rep_right_eq_zero hlr (isSturmLiouvilleWeakSol_iff.1 hu).1
  have hu₃_lp : MemLp u₃ 2 (volume.restrict (Ioo xl xr)) :=
    Lp.memLp (W1p.gradient (wkpThreeSecondDerivW1p xl xr u))
  have hu₂_lp : MemLp u₂ 2 (volume.restrict (Ioo xl xr)) :=
    memLp_two_of_integrableOn_sq
      (((continuous_h3Deriv2Rep hlr u).continuousOn.mono Ioo_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioo)
      (((continuous_h3Deriv2Rep hlr u).continuousOn.pow 2).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self)
  have hsb_grad : W1p.gradient (sourceBubbleH10 hlr hβ₀ hβ_ge hβ_cd hB F hmesh :
      W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) =ᵐ[volume.restrict (Ioo xl xr)]
      fun x ↦ -(1 / 2 : ℝ) * W1p.gradient Rf₀ x * subdivisionCellBubble mesh x -
        (1 / 2 : ℝ) * (f x / β x) * subdivisionCellBubbleDeriv mesh x := by
    have hex := (exists_sourceBubble_data hlr hβ₀ hβ_ge hβ_cd hB F hmesh).choose_spec.choose_spec
    have hRf_eq : W1p.gradient (exists_sourceBubble_data hlr hβ₀ hβ_ge hβ_cd hB F
        hmesh).choose_spec.choose = W1p.gradient Rf₀ :=
      w1p_gradient_eq_of_value_ae_eq (hex.1.trans hRf₀.symm)
    have hf_ae : (fun x ↦ W1p.intervalRepresentativeL hlr F (projIcc xl xr hlr.le x)) =ᵐ[
        volume.restrict (Ioo xl xr)] f :=
      (W1p.value_ae_eq_intervalRepresentativeL hlr F).symm.trans hF
    filter_upwards [hex.2.2, hf_ae] with x h1 h2
    change W1p.gradient ((exists_sourceBubble_data hlr hβ₀ hβ_ge hβ_cd hB F hmesh).choose :
      W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) x = _
    rw [h1, hRf_eq, h2]
  have hmb_grad : ∀ i : Fin N,
      W1p.gradient (modifiedBasisH10 hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh i :
        W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) =ᵐ[volume.restrict (Ioo xl xr)]
      fun x ↦ globalHatBasisDeriv mesh i.succ.castSucc x -
        (1 / 2 : ℝ) * W1p.gradient Rβ₀ x * subdivisionCellBubble mesh x *
          globalHatBasisDeriv mesh i.succ.castSucc x -
        (1 / 2 : ℝ) * (deriv β x / β x) * subdivisionCellBubbleDeriv mesh x *
          globalHatBasisDeriv mesh i.succ.castSucc x +
        (1 / 2 : ℝ) * W1p.gradient Rq₀ x * subdivisionCellBubble mesh x *
          globalHatBasis mesh i.succ.castSucc x +
        (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubbleDeriv mesh x *
          globalHatBasis mesh i.succ.castSucc x +
        (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubble mesh x *
          globalHatBasisDeriv mesh i.succ.castSucc x := by
    intro i
    have hex := (exists_modifiedBasis_terms hlr hβ₀ hβ_ge hβ_cd hB
      hq_cont hQ hmesh i).choose_spec.choose_spec.choose_spec
    have hRβ_eq : W1p.gradient (exists_modifiedBasis_terms hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ
        hmesh i).choose_spec.choose = W1p.gradient Rβ₀ :=
      w1p_gradient_eq_of_value_ae_eq (hex.1.trans hRβ₀.symm)
    have hRq_eq : W1p.gradient (exists_modifiedBasis_terms hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ
        hmesh i).choose_spec.choose_spec.choose = W1p.gradient Rq₀ :=
      w1p_gradient_eq_of_value_ae_eq (hex.2.1.trans hRq₀.symm)
    filter_upwards [hex.2.2.2] with x hx
    have hRβ_x : W1p.gradient (exists_modifiedBasis_terms hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ
        hmesh i).choose_spec.choose x = W1p.gradient Rβ₀ x :=
      congrFun (congrArg (fun g : Lp ℝ 2 (volume.restrict (Ioo xl xr)) ↦ (g : ℝ → ℝ)) hRβ_eq) x
    have hRq_x : W1p.gradient (exists_modifiedBasis_terms hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ
        hmesh i).choose_spec.choose_spec.choose x = W1p.gradient Rq₀ x :=
      congrFun (congrArg (fun g : Lp ℝ 2 (volume.restrict (Ioo xl xr)) ↦ (g : ℝ → ℝ)) hRq_eq) x
    exact hx.trans (congrArg₂ (fun u v ↦
      globalHatBasisDeriv mesh i.succ.castSucc x -
        (1 / 2 : ℝ) * u * subdivisionCellBubble mesh x *
          globalHatBasisDeriv mesh i.succ.castSucc x -
        (1 / 2 : ℝ) * (deriv β x / β x) * subdivisionCellBubbleDeriv mesh x *
          globalHatBasisDeriv mesh i.succ.castSucc x +
        (1 / 2 : ℝ) * v * subdivisionCellBubble mesh x *
          globalHatBasis mesh i.succ.castSucc x +
        (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubbleDeriv mesh x *
          globalHatBasis mesh i.succ.castSucc x +
        (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubble mesh x *
          globalHatBasisDeriv mesh i.succ.castSucc x) hRβ_x hRq_x)
  have hg_ae : ((W1p.gradient (Wkp.firstOrder 2 u) - W1p.gradient (compactComparisonInterpH10 hlr
      hβ₀ hβ_ge hβ_cd hB hq_cont hQ F hmesh u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
      Lp ℝ 2 (volume.restrict (Ioo xl xr))) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)]
      fun x ↦ u₁ x - (-(1 / 2 : ℝ) * W1p.gradient Rf₀ x * subdivisionCellBubble mesh x -
        (1 / 2 : ℝ) * (f x / β x) * subdivisionCellBubbleDeriv mesh x +
        ∑ i : Fin N, u₀ (mesh i.succ.castSucc) *
          (globalHatBasisDeriv mesh i.succ.castSucc x -
          (1 / 2 : ℝ) * W1p.gradient Rβ₀ x * subdivisionCellBubble mesh x *
            globalHatBasisDeriv mesh i.succ.castSucc x -
          (1 / 2 : ℝ) * (deriv β x / β x) * subdivisionCellBubbleDeriv mesh x *
            globalHatBasisDeriv mesh i.succ.castSucc x +
          (1 / 2 : ℝ) * W1p.gradient Rq₀ x * subdivisionCellBubble mesh x *
            globalHatBasis mesh i.succ.castSucc x +
          (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubbleDeriv mesh x *
            globalHatBasis mesh i.succ.castSucc x +
          (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubble mesh x *
            globalHatBasisDeriv mesh i.succ.castSucc x)) := by
    have hsum_g : W1p.gradient (compactComparisonInterpH10 hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ F hmesh
        u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) =
        W1p.gradient (sourceBubbleH10 hlr hβ₀ hβ_ge hβ_cd hB F hmesh :
          W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) +
        ∑ i : Fin N, u₀ (mesh i.succ.castSucc) •
          W1p.gradient (modifiedBasisH10 hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh i :
            W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) := by
      rw [compactComparisonInterpH10, ← W1p.gradientL_apply, Submodule.coe_add, Submodule.coe_sum,
        map_add, map_sum, W1p.gradientL_apply]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Submodule.coe_smul, map_smul, W1p.gradientL_apply]
    rw [hsum_g]
    filter_upwards [Lp.coeFn_sub (W1p.gradient (Wkp.firstOrder 2 u)) _,
      Lp.coeFn_add (W1p.gradient (sourceBubbleH10 hlr hβ₀ hβ_ge hβ_cd hB F hmesh :
        W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)) _,
      gradient_firstOrder_ae_eq_h3Deriv1Rep hlr u, hsb_grad,
      coeFn_sum_smul_ae _ _ _ hmb_grad] with x hsub hadd h0 h1 h2
    rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, h0, h1, h2]
  have hh_nn := subdivisionMeshSize_nonneg hmesh.strictMono.monotone
  have hu3_sum : (∑ k : Fin (N + 1), ∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (u₃ r) ^ 2) ≤
      ‖u‖ ^ 2 := by
    rw [← setIntegral_Ioo_eq_sum_cell_integral hmesh hu₃_lp.integrable_sq]
    have hsq : ∫ r in Ioo xl xr, (u₃ r) ^ 2 =
        ‖W1p.gradient (wkpThreeSecondDerivW1p xl xr u)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [u₃]; rw [RCLike.inner_apply, conj_trivial, sq]
    rw [hsq]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_wkpThreeSecondDerivW1p_le u) 2
  have hu2_sum : (∑ k : Fin (N + 1), ∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (u₂ r) ^ 2) ≤
      ‖u‖ ^ 2 := by
    rw [← setIntegral_Ioo_eq_sum_cell_integral hmesh hu₂_lp.integrable_sq]
    have hsq : ∫ r in Ioo xl xr, (u₂ r) ^ 2 =
        ‖W1p.value (wkpThreeSecondDerivW1p xl xr u)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ((value_wkpThreeSecondDerivW1p_ae_eq_h3Deriv2Rep hlr u).mono
        fun x hx ↦ ?_)
      dsimp only [u₂]; rw [RCLike.inner_apply, conj_trivial, hx, sq]
    rw [hsq]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_value_wkpThreeSecondDerivW1p_le u) 2
  have hH_sum : (∑ k : Fin (N + 1), ∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (H_lp r) ^ 2) ≤
      ‖H_lp‖ ^ 2 := by
    rw [← setIntegral_Ioo_eq_sum_cell_integral hmesh (Lp.memLp H_lp).integrable_sq]
    have hsq : ∫ r in Ioo xl xr, (H_lp r) ^ 2 = ‖H_lp‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
    exact hsq.le
  have hH_ae : ∀ᵐ x ∂volume.restrict (Ioo xl xr),
      |u₃ x| + |W1p.gradient Rf₀ x| + Mu1 * |W1p.gradient Rβ₀ x| +
        Mu0 * |W1p.gradient Rq₀ x| + Mu1 * Mq' = H_lp x := by
    have hc0 : MemLp (fun _ : ℝ ↦ Mu1 * Mq') 2 (volume.restrict (Ioo xl xr)) := memLp_const _
    filter_upwards [
      Lp.coeFn_add ((Lp.memLp (W1p.gradient (wkpThreeSecondDerivW1p xl xr u))).norm.toLp _ +
        (Lp.memLp (W1p.gradient Rf₀)).norm.toLp _ +
        Mu1 • (Lp.memLp (W1p.gradient Rβ₀)).norm.toLp _ +
        Mu0 • (Lp.memLp (W1p.gradient Rq₀)).norm.toLp _) (hc0.toLp _),
      Lp.coeFn_add ((Lp.memLp (W1p.gradient (wkpThreeSecondDerivW1p xl xr u))).norm.toLp _ +
        (Lp.memLp (W1p.gradient Rf₀)).norm.toLp _ +
        Mu1 • (Lp.memLp (W1p.gradient Rβ₀)).norm.toLp _)
        (Mu0 • (Lp.memLp (W1p.gradient Rq₀)).norm.toLp _),
      Lp.coeFn_add ((Lp.memLp (W1p.gradient (wkpThreeSecondDerivW1p xl xr u))).norm.toLp _ +
        (Lp.memLp (W1p.gradient Rf₀)).norm.toLp _)
        (Mu1 • (Lp.memLp (W1p.gradient Rβ₀)).norm.toLp _),
      Lp.coeFn_add ((Lp.memLp (W1p.gradient (wkpThreeSecondDerivW1p xl xr u))).norm.toLp _)
        ((Lp.memLp (W1p.gradient Rf₀)).norm.toLp _),
      Lp.coeFn_smul Mu1 ((Lp.memLp (W1p.gradient Rβ₀)).norm.toLp _),
      Lp.coeFn_smul Mu0 ((Lp.memLp (W1p.gradient Rq₀)).norm.toLp _),
      (Lp.memLp (W1p.gradient (wkpThreeSecondDerivW1p xl xr u))).norm.coeFn_toLp,
      (Lp.memLp (W1p.gradient Rf₀)).norm.coeFn_toLp,
      (Lp.memLp (W1p.gradient Rβ₀)).norm.coeFn_toLp,
      (Lp.memLp (W1p.gradient Rq₀)).norm.coeFn_toLp,
      hc0.coeFn_toLp] with x a1 a2 a3 a4 s1 s2 n1 n2 n3 n4 c0
    change _ = (((Lp.memLp (W1p.gradient (wkpThreeSecondDerivW1p xl xr u))).norm.toLp _ +
      (Lp.memLp (W1p.gradient Rf₀)).norm.toLp _ +
      Mu1 • (Lp.memLp (W1p.gradient Rβ₀)).norm.toLp _ +
      Mu0 • (Lp.memLp (W1p.gradient Rq₀)).norm.toLp _) + hc0.toLp _) x
    rw [a1, Pi.add_apply, a2, Pi.add_apply, a3, Pi.add_apply, a4, Pi.add_apply,
      s1, Pi.smul_apply, s2, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      n1, n2, n3, n4, c0, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  have hint_all : IntegrableOn (fun x ↦
      ((W1p.gradient (Wkp.firstOrder 2 u) - W1p.gradient (compactComparisonInterpH10 hlr hβ₀
        hβ_ge hβ_cd hB hq_cont hQ F hmesh u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
        Lp ℝ 2 (volume.restrict (Ioo xl xr))) x) ^ 2) (Ioo xl xr) volume :=
    (Lp.memLp _).integrable_sq
  have hcell : ∀ k : Fin (N + 1),
      (∫ x in Ioo (mesh k.castSucc) (mesh k.succ),
        (u₁ x - (-(1 / 2 : ℝ) * W1p.gradient Rf₀ x * subdivisionCellBubble mesh x -
          (1 / 2 : ℝ) * (f x / β x) * subdivisionCellBubbleDeriv mesh x +
          ∑ i : Fin N, u₀ (mesh i.succ.castSucc) * (
            globalHatBasisDeriv mesh i.succ.castSucc x -
            (1 / 2 : ℝ) * W1p.gradient Rβ₀ x * subdivisionCellBubble mesh x *
              globalHatBasisDeriv mesh i.succ.castSucc x -
            (1 / 2 : ℝ) * (deriv β x / β x) * subdivisionCellBubbleDeriv mesh x *
              globalHatBasisDeriv mesh i.succ.castSucc x +
            (1 / 2 : ℝ) * W1p.gradient Rq₀ x * subdivisionCellBubble mesh x *
              globalHatBasis mesh i.succ.castSucc x +
            (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubbleDeriv mesh x *
              globalHatBasis mesh i.succ.castSucc x +
            (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubble mesh x *
              globalHatBasisDeriv mesh i.succ.castSucc x))) ^ 2) ≤
      4 * (2 * subdivisionMeshSize mesh ^ 4 *
        (∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (u₃ r) ^ 2)) +
      4 * (Mβ ^ 2 * subdivisionMeshSize mesh ^ 4 *
        (∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (u₂ r) ^ 2)) +
      4 * (Mq' ^ 2 * (xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 4 *
        (∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (u₂ r) ^ 2)) +
      4 * (subdivisionMeshSize mesh ^ 4 *
        (∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (H_lp r) ^ 2)) := by
    intro k
    have hk_Ioo : Ioo (mesh k.castSucc) (mesh k.succ) ⊆ Ioo xl xr :=
      Ioo_subset_Ioo (hmesh.isIntervalSubdivision.mem_Icc k.castSucc).1
        (hmesh.isIntervalSubdivision.mem_Icc k.succ).2
    have h_int_a : IntegrableOn (fun x ↦
        (u₁ x - (-(1 / 2 : ℝ) * W1p.gradient Rf₀ x * subdivisionCellBubble mesh x -
          (1 / 2 : ℝ) * (f x / β x) * subdivisionCellBubbleDeriv mesh x +
          ∑ i : Fin N, u₀ (mesh i.succ.castSucc) * (
            globalHatBasisDeriv mesh i.succ.castSucc x -
            (1 / 2 : ℝ) * W1p.gradient Rβ₀ x * subdivisionCellBubble mesh x *
              globalHatBasisDeriv mesh i.succ.castSucc x -
            (1 / 2 : ℝ) * (deriv β x / β x) * subdivisionCellBubbleDeriv mesh x *
              globalHatBasisDeriv mesh i.succ.castSucc x +
            (1 / 2 : ℝ) * W1p.gradient Rq₀ x * subdivisionCellBubble mesh x *
              globalHatBasis mesh i.succ.castSucc x +
            (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubbleDeriv mesh x *
              globalHatBasis mesh i.succ.castSucc x +
            (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubble mesh x *
              globalHatBasisDeriv mesh i.succ.castSucc x))) ^ 2)
        (Ioo (mesh k.castSucc) (mesh k.succ)) volume :=
      (hint_all.mono_set hk_Ioo).congr_fun_ae
        ((ae_restrict_of_ae_restrict_of_subset hk_Ioo hg_ae).mono fun x hx ↦ by
          dsimp only; exact congrArg (· ^ 2) hx)
    exact gradient_cell_l2_sq_le hlr hβ₀ hβ_ge hβ_cd hq_cont hMβ hMq'0 hMq' hMu1_nn
      hMu0 hMu1 hH_ae hmesh hode hu₀_xl hu₀_xr hu₂_lp k h_int_a
  have hsq_tot : ‖W1p.gradient (Wkp.firstOrder 2 u) - W1p.gradient (compactComparisonInterpH10 hlr
      hβ₀ hβ_ge hβ_cd hB hq_cont hQ F hmesh u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)‖ ^ 2 ≤
      (C_grad * subdivisionMeshSize mesh ^ 2) ^ 2 := by
    rw [norm_lp_two_sq_eq_sum_cell_integral hmesh hg_ae]
    have hsum_le : (∑ k : Fin (N + 1), ∫ x in Ioo (mesh k.castSucc) (mesh k.succ),
        (u₁ x - (-(1 / 2 : ℝ) * W1p.gradient Rf₀ x * subdivisionCellBubble mesh x -
          (1 / 2 : ℝ) * (f x / β x) * subdivisionCellBubbleDeriv mesh x +
          ∑ i : Fin N, u₀ (mesh i.succ.castSucc) * (
            globalHatBasisDeriv mesh i.succ.castSucc x -
            (1 / 2 : ℝ) * W1p.gradient Rβ₀ x * subdivisionCellBubble mesh x *
              globalHatBasisDeriv mesh i.succ.castSucc x -
            (1 / 2 : ℝ) * (deriv β x / β x) * subdivisionCellBubbleDeriv mesh x *
              globalHatBasisDeriv mesh i.succ.castSucc x +
            (1 / 2 : ℝ) * W1p.gradient Rq₀ x * subdivisionCellBubble mesh x *
              globalHatBasis mesh i.succ.castSucc x +
            (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubbleDeriv mesh x *
              globalHatBasis mesh i.succ.castSucc x +
            (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubble mesh x *
              globalHatBasisDeriv mesh i.succ.castSucc x))) ^ 2) ≤
        4 * (2 * subdivisionMeshSize mesh ^ 4 * ‖u‖ ^ 2) +
        4 * (Mβ ^ 2 * subdivisionMeshSize mesh ^ 4 * ‖u‖ ^ 2) +
        4 * (Mq' ^ 2 * (xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 4 * ‖u‖ ^ 2) +
        4 * (subdivisionMeshSize mesh ^ 4 * ‖H_lp‖ ^ 2) := by
      refine (Finset.sum_le_sum fun k _ ↦ hcell k).trans ?_
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hu3_sum (by positivity)) (by norm_num))
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hu2_sum (by positivity)) (by norm_num)))
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hu2_sum (by positivity)) (by norm_num)))
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hH_sum (by positivity)) (by norm_num))
    refine hsum_le.trans ?_
    have hcoeff : 4 * (2 * ‖u‖ ^ 2 + Mβ ^ 2 * ‖u‖ ^ 2 + Mq' ^ 2 * (xr - xl) ^ 2 * ‖u‖ ^ 2 +
        ‖H_lp‖ ^ 2) ≤ C_grad ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; linarith
    calc
      4 * (2 * subdivisionMeshSize mesh ^ 4 * ‖u‖ ^ 2) +
          4 * (Mβ ^ 2 * subdivisionMeshSize mesh ^ 4 * ‖u‖ ^ 2) +
          4 * (Mq' ^ 2 * (xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 4 * ‖u‖ ^ 2) +
          4 * (subdivisionMeshSize mesh ^ 4 * ‖H_lp‖ ^ 2) =
          (4 * (2 * ‖u‖ ^ 2 + Mβ ^ 2 * ‖u‖ ^ 2 + Mq' ^ 2 * (xr - xl) ^ 2 * ‖u‖ ^ 2 +
            ‖H_lp‖ ^ 2)) * subdivisionMeshSize mesh ^ 4 := by ring
      _ ≤ C_grad ^ 2 * subdivisionMeshSize mesh ^ 4 :=
        mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hh_nn 4)
      _ = (C_grad * subdivisionMeshSize mesh ^ 2) ^ 2 := by ring
  rwa [← sq_le_sq₀ (norm_nonneg _) (by positivity)]

/-- **Second-order (`O(h²)`) `H¹` interpolation estimate** for `compactComparisonInterpH10`
(`v_h^{new}`) when `u ∈ H³(xl, xr)` solves the Sturm–Liouville BVP. -/
theorem norm_sub_compactComparisonInterpH10_le {xl xr β₀ : ℝ} {β q f : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    (hF : W1p.value F =ᵐ[volume.restrict (Ioo xl xr)] f)
    (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3)
    (hu : IsSturmLiouvilleWeakSol xl xr β q f (Wkp.firstOrder 2 u)) :
    ∃ C_int > 0, ∀ {N : ℕ} {mesh : Fin (N + 2) → ℝ}
      (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr),
      ‖Wkp.firstOrder 2 u - (compactComparisonInterpH10 hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ F hmesh
        u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)‖ ≤
        C_int * subdivisionMeshSize mesh ^ 2 := by
  obtain ⟨C_val, hC_val, hval⟩ :=
    norm_value_sub_compactComparisonInterpH10_le hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ F hF u hu
  obtain ⟨C_grad, hC_grad, hgrad⟩ :=
    norm_gradient_sub_compactComparisonInterpH10_le hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ F hF u hu
  refine ⟨Real.sqrt (C_val ^ 2 + C_grad ^ 2), by positivity, fun {N} {mesh} hmesh ↦ ?_⟩
  have hh_nn := subdivisionMeshSize_nonneg hmesh.strictMono.monotone
  have hsq : ‖Wkp.firstOrder 2 u - (compactComparisonInterpH10 hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ
      F hmesh u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)‖ ^ 2 ≤
      (Real.sqrt (C_val ^ 2 + C_grad ^ 2) * subdivisionMeshSize mesh ^ 2) ^ 2 := by
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      ← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply, Wkp.value_firstOrder,
      ← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply]
    have hv2 := pow_le_pow_left₀ (norm_nonneg _) (hval hmesh) 2
    have hg2 := pow_le_pow_left₀ (norm_nonneg _) (hgrad hmesh) 2
    calc
      ‖Wkp.value 3 u - W1p.value (compactComparisonInterpH10 hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ
          F hmesh u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)‖ ^ 2 +
          ‖W1p.gradient (Wkp.firstOrder 2 u) -
              W1p.gradient (compactComparisonInterpH10 hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ
                F hmesh u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)‖ ^ 2
          ≤ (C_val * subdivisionMeshSize mesh ^ 2) ^ 2 +
              (C_grad * subdivisionMeshSize mesh ^ 2) ^ 2 := add_le_add hv2 hg2
      _ = (C_val ^ 2 + C_grad ^ 2) * subdivisionMeshSize mesh ^ 4 := by ring
      _ = (Real.sqrt (C_val ^ 2 + C_grad ^ 2) * subdivisionMeshSize mesh ^ 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rwa [← sq_le_sq₀ (norm_nonneg _) (by positivity)]

end CompactInterpolation

end Papers.arxiv_2108_06627

end
